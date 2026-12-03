//! Deterministic SplitMix64 PRNG with fixed seeds (zero dependencies).

#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub const fn new(seed: u64) -> Self {
        SplitMix64 { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Unbiased integer in `[0, bound)`.
    pub fn gen_range_usize(&mut self, bound: usize) -> usize {
        assert!(bound > 0, "SplitMix64::gen_range_usize requires bound > 0");
        let b = bound as u64;
        let threshold = (u64::MAX - b + 1) % b;
        loop {
            let r = self.next_u64();
            if r >= threshold {
                return (r % b) as usize;
            }
        }
    }

    /// Unbiased integer in `[lo, hi]` inclusive.
    pub fn gen_range_i128(&mut self, lo: i128, hi: i128) -> i128 {
        assert!(lo <= hi, "SplitMix64::gen_range_i128 requires lo <= hi");
        let span = (hi - lo) as u128 + 1;
        assert!(span <= u64::MAX as u128);
        let offset = self.gen_range_usize(span as usize) as i128;
        lo + offset
    }

    pub fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.gen_range_usize(i + 1);
            slice.swap(i, j);
        }
    }
}
