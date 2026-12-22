"""Check the chord restriction against the published main Figure 1b means.

Pass the authors' Source Data workbook as the sole argument for offline use.
Otherwise fetch that workbook in memory. Only summary statistics are printed.
"""
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import sys
from urllib.request import urlopen
from xml.etree import ElementTree as ET
from zipfile import ZipFile

SOURCE = "https://media.springernature.com/original/springer-static/esm/art%3A10.1038%2Fs41467-021-21050-5/MediaObjects/41467_2021_21050_MOESM6_ESM.xlsx"
DIGEST = "db13e4f00013d3bcd63c3d0c2f85710af22f38c018c14bdecc484c5c29abc47e"


def sheet(data, *, inset=False):
    number, title, size = (4, "Figure 1b (insert)", 10) if inset else (3, "Figure 1b", 11)
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError("Workbook changed. Review the source and column meanings.")
    with ZipFile(BytesIO(data)) as book:
        names = ET.fromstring(book.read("xl/workbook.xml")).findall(".//{*}sheet")
        assert names[number-1].get("name") == title
        labels = ["".join(item.itertext()) for item in ET.fromstring(book.read("xl/sharedStrings.xml"))]
        cells = {}
        for cell in ET.fromstring(book.read(f"xl/worksheets/sheet{number}.xml")).findall(".//{*}c"):
            value = cell.findtext("{*}v")
            if value:
                cells[cell.get("r")] = labels[int(value)] if cell.get("t") == "s" else F(value)
    assert cells["A1"] == title
    assert [cells[col+"2"] for col in "BCD"] == ["so_start_freq", "avg", "CI95"]
    rows = {cells[f"B{i}"]: (cells[f"C{i}"], cells[f"D{i}"]) for i in range(3, size+3)}
    assert len(rows) == size and min(rows) == 0 and max(rows) == 1
    return rows


def gaps(rows):
    a, ha = rows[0]
    d, hd = rows[1]
    for x, (y, h) in sorted(rows.items()):
        if 0 < x < 1:
            gap = y - ((1-x)*a + x*d)
            radius = h + (1-x)*ha + x*hd
            yield x, gap, gap-radius, gap+radius


def read_workbook():
    if len(sys.argv) == 2:
        data = Path(sys.argv[1]).read_bytes()
    else:
        with urlopen(SOURCE, timeout=30) as response:
            data = response.read(5_000_001)
    return data


def main():
    results = list(gaps(sheet(read_workbook())))
    print("initial fraction, gap, lower, upper")
    for row in results:
        print(", ".join(f"{float(v):.5f}" for v in row))
    assert sum(g < 0 for _, g, _, _ in results) == 6
    assert sum(g > 0 for _, g, _, _ in results) == 3
    assert sum(hi < 0 for _, _, _, hi in results) == 2
    assert sum(lo > 0 for _, _, lo, _ in results) == 1
    print("Two negative and one positive gap persist across the plotted error bars.")


if __name__ == "__main__":
    main()
