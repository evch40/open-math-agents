import SkylineBoundary

namespace SkylineCut
open OMA.S_oeis_a401614

def longPeak (L R : ℕ) : Fin 5 → ℕ := ![L,2,4,2,R]
def shortPeak (L R : ℕ) : Fin 4 → ℕ := ![L,3,3,R]

theorem shortPeak_complete (L R : ℕ) (hL : 3 ≤ L) (hR : 3 ≤ R)
    (i j : Fin 4) (hne : i ≠ j) : Sees (shortPeak L R) i j := by
  let h := shortPeak L R
  have hfloor (v : Fin 4) : 3 ≤ h v := by
    fin_cases v <;> simp [h,shortPeak,hL,hR]
  have forward {u v : Fin 4} (huv : u < v) : Sees h u v := by
    refine ⟨huv.ne, fun k hk => ?_⟩
    have e : u < k ∧ k < v := hk.resolve_right
      (fun z => (not_lt_of_ge huv.le) (z.1.trans z.2))
    have hu : (u : ℤ) < k := by exact_mod_cast e.1
    have hv : (k : ℤ) < v := by exact_mod_cast e.2
    have kcase : k = 1 ∨ k = 2 := by
      have ult := u.isLt
      have vlt := v.isLt
      change u.val < k.val ∧ k.val < v.val at e
      have kk : k.val = 1 ∨ k.val = 2 := by omega
      rcases kk with kk|kk
      · exact Or.inl (Fin.ext kk)
      · exact Or.inr (Fin.ext kk)
    have hk3 : h k = 3 := by
      rcases kcase with rfl | rfl <;> rfl
    rw [abs_of_nonneg (show 0 ≤ (v : ℤ)-u by omega),
      abs_of_nonneg (show 0 ≤ (v : ℤ)-k by omega),
      abs_of_nonneg (show 0 ≤ (k : ℤ)-u by omega), hk3]
    have a := mul_le_mul_of_nonneg_right
      (show (3 : ℤ) ≤ h u by exact_mod_cast hfloor u)
      (show 0 ≤ (v : ℤ)-k by omega)
    have b := mul_le_mul_of_nonneg_right
      (show (3 : ℤ) ≤ h v by exact_mod_cast hfloor v)
      (show 0 ≤ (k : ℤ)-u by omega)
    calc
      _ = (3 : ℤ) * ((v : ℤ)-k) + 3 * ((k : ℤ)-u) := by push_cast; ring
      _ ≤ _ := add_le_add a b
  rcases lt_or_gt_of_ne hne with e|e
  · exact forward e
  · exact sees_symm (forward e)

theorem shortPeak_degree (L R : ℕ) (hL : 3 ≤ L) (hR : 3 ≤ R)
    (i : Fin 4) : deg (shortPeak L R) i = 3 := by
  classical
  unfold deg
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have e : (Finset.univ.filter fun j => Sees (shortPeak L R) i j) =
      Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    exact ⟨fun v => v.1.symm, fun ne => shortPeak_complete L R hL hR i j ne.symm⟩
  rw [e,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]

theorem shortPeak_cost (L R : ℕ) :
    (∑ i, shortPeak L R i) + 2 = ∑ i, longPeak L R i := by
  simp [shortPeak,longPeak,Fin.sum_univ_succ]
  omega

/-- This shortening preserves both terminal degrees, fixes the new interior
heights, and costs exactly two. It is a local statement, not an assertion that
longPeak or shortPeak is globally valid with arbitrarily chosen terminals. -/
theorem shorten_peak (L R : ℕ) (hL : 3 ≤ L) (hR : 3 ≤ R)
    (left_old : deg (longPeak L R) 0 = 3)
    (right_old : deg (longPeak L R) 4 = 3) :
    deg (shortPeak L R) 0 = deg (longPeak L R) 0 ∧
    deg (shortPeak L R) 3 = deg (longPeak L R) 4 ∧
    (∀ i : Fin 4, i ≠ 0 → i ≠ 3 → deg (shortPeak L R) i = shortPeak L R i) ∧
    (∑ i, shortPeak L R i) + 2 = ∑ i, longPeak L R i := by
  refine ⟨(shortPeak_degree L R hL hR 0).trans left_old.symm,
    (shortPeak_degree L R hL hR 3).trans right_old.symm, ?_,
    shortPeak_cost L R⟩
  intro i hi hj
  rw [shortPeak_degree L R hL hR]
  fin_cases i <;> first | contradiction | rfl

/-- Comparing slopes after shortening the horizontal span 4→3. -/
theorem shorten_peak_slope (L R : ℤ) (a b : ℚ)
    (old_left : a > (R-L : ℤ) / (4:ℚ))
    (old_right : (R-L : ℤ) / (4:ℚ) > b)
    (left_margin : R ≤ L ∨ a > (R-L : ℤ) / (3:ℚ))
    (right_margin : L ≤ R ∨ (R-L : ℤ) / (3:ℚ) > b) :
    a > (R-L : ℤ) / (3:ℚ) ∧ (R-L : ℤ) / (3:ℚ) > b := by
  constructor
  · rcases left_margin with h|h
    · have h' : (R:ℚ) ≤ L := by exact_mod_cast h
      push_cast at old_left ⊢
      linarith
    · exact h
  · rcases right_margin with h|h
    · have h' : (L:ℚ) ≤ R := by exact_mod_cast h
      push_cast at old_right ⊢
      linarith
    · exact h

end SkylineCut
