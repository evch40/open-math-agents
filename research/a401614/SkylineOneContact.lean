import SkylineMaxGap

namespace SkylineCut
open OMA.S_oeis_a401614

/-- If the neighbor immediately right of p is its only visible roof through j,
then every later roof through j lies strictly below the continuation of that
first secant. A first roof reaching the secant would itself be visible. -/
theorem below_first_secant {n : ℕ} (h : Fin n → ℕ) {p f j : Fin n}
    (hf : f.val = p.val+1) (fj : f < j)
    (hno : ∀ x, f < x → x ≤ j → ¬ Sees h p x) :
    (h j : ℤ) < (h p : ℤ) + ((h f : ℤ)-(h p : ℤ))*((j : ℤ)-p) := by
  have hfz : (f : ℤ) = p + 1 := by exact_mod_cast hf
  have aux : ∀ m (x : Fin n), x.val = m → f < x → x ≤ j →
      (h x : ℤ) < (h p : ℤ) + ((h f : ℤ)-(h p : ℤ))*((x : ℤ)-p) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x hx fx xj
      by_contra! hline
      have pfx : p < x := by
        change p.val < x.val
        change f.val < x.val at fx
        omega
      have vis : Sees h p x := by
        refine ⟨pfx.ne, fun k hk => ?_⟩
        have w : p < k ∧ k < x := hk.resolve_right
          (fun z => (not_lt_of_ge pfx.le) (z.1.trans z.2))
        have pkz : (p : ℤ) < k := by exact_mod_cast w.1
        have kxz : (k : ℤ) < x := by exact_mod_cast w.2
        have kk : (h k : ℤ) ≤ (h p : ℤ) + ((h f : ℤ)-(h p : ℤ))*((k : ℤ)-p) := by
          have fk : f ≤ k := by
            change f.val ≤ k.val
            have pk : p.val < k.val := w.1
            omega
          rcases lt_or_eq_of_le fk with fk|eq
          · have klt : k.val < m := by have t : k.val < x.val := w.2; omega
            exact (ih k.val klt k rfl fk (w.2.le.trans xj)).le
          · subst k
            rw [hfz]
            ring_nf
            exact le_rfl
        have up := mul_le_mul_of_nonneg_right kk (show 0 ≤ (x : ℤ)-p by omega)
        have down := mul_le_mul_of_nonneg_right hline (show 0 ≤ (k : ℤ)-p by omega)
        rw [abs_of_nonneg (show 0 ≤ (x : ℤ)-p by omega),
          abs_of_nonneg (show 0 ≤ (x : ℤ)-k by omega),
          abs_of_nonneg (show 0 ≤ (k : ℤ)-p by omega)]
        nlinarith only [up,down]
      exact hno x fx xj vis
  exact aux j.val j rfl fj le_rfl

/-- A shared algebraic obstruction covers the tail and interior-gap cases.
Use r=1 for tails and r=2 for an interior gap. -/
theorem one_contact_arithmetic (H x y m r : ℤ)
    (hr : r ≤ x) (hx : x < H) (hm : x-r+1 ≤ m) (hy : r ≤ y) :
    H + (x-H)*m ≤ y := by
  have disc := mul_nonneg
    (show 0 ≤ x-r by omega) (show 0 ≤ H-x-1 by omega)
  have mono := mul_le_mul_of_nonneg_right hm (show 0 ≤ H-x by omega)
  nlinarith only [disc,mono,hy]

theorem one_contact_obstruction {n : ℕ} (h : Fin n → ℕ) {p f j : Fin n}
    (r : ℤ) (hf : f.val = p.val+1) (fj : f < j)
    (hno : ∀ x, f < x → x ≤ j → ¬ Sees h p x)
    (rf : r ≤ (h f : ℤ)) (low : h f < h p)
    (len : (h f : ℤ)-r+1 ≤ (j : ℤ)-p) (rj : r ≤ (h j : ℤ)) : False := by
  have hh := below_first_secant h hf fj hno
  have bound := one_contact_arithmetic (h p) (h f) (h j) ((j : ℤ)-p) r
    rf (by exact_mod_cast low) len rj
  exact (not_lt_of_ge bound) hh

end SkylineCut
