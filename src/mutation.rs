//! The switch of the `mutate` modules, whose constants name the ways a test can break the code.

/// Defines `set` and `on`. The mutation selected for the current thread is in `ID`.
macro_rules! switch {
    () => {
        #[cfg(feature = "mutate")]
        thread_local!(static ID: std::cell::Cell<u32> = const { std::cell::Cell::new(0) });

        /// select the mutation for the current thread (0 = none)
        #[cfg(feature = "mutate")]
        pub fn set(id: u32) {
            ID.with(|m| m.set(id));
        }

        /// whether mutation id is selected in the current thread
        #[cfg(feature = "mutate")]
        #[inline(always)]
        pub fn on(id: u32) -> bool {
            ID.with(|m| m.get() == id)
        }

        /// whether mutation id is selected: never, without the feature `mutate`
        #[cfg(not(feature = "mutate"))]
        #[inline(always)]
        pub fn on(_id: u32) -> bool {
            false
        }
    };
}
pub(crate) use switch;
