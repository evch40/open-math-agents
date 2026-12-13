import SkylineCut

namespace SkylineCut
open OMA.S_oeis_a401614

theorem chord_below {n : ℕ} {h : Fin n → ℕ} {a b k : Fin n}
    (ab : a < b) (hS : Sees h a b) (ak : a ≤ k) (kb : k ≤ b) :
    (h k : ℤ) * ((b : ℤ) - a) ≤
      (h a : ℤ) * ((b : ℤ) - k) + (h b : ℤ) * ((k : ℤ) - a) := by
  rcases lt_or_eq_of_le ak with ak' | rfl
  · rcases lt_or_eq_of_le kb with kb' | rfl
    · have ab' : (a : ℤ) < b := by exact_mod_cast ab
      have akZ : (a : ℤ) < k := by exact_mod_cast ak'
      have kbZ : (k : ℤ) < b := by exact_mod_cast kb'
      have w := hS.2 k (Or.inl ⟨ak',kb'⟩)
      rw [abs_of_nonneg (show 0 ≤ (b : ℤ)-a by omega),
        abs_of_nonneg (show 0 ≤ (b : ℤ)-k by omega),
        abs_of_nonneg (show 0 ≤ (k : ℤ)-a by omega)] at w
      exact w
    · simp
  · simp

/-- If a,b are global extreme indices and their incident hull chords at p
strictly decrease in slope, p separates the visibility graph. -/
theorem cut_of_endpoint_chords {n : ℕ} (h : Fin n → ℕ) (a p b : Fin n)
    (ha : ∀ i, a ≤ i) (hb : ∀ i, i ≤ b) (ap : a < p) (pb : p < b)
    (hl : Sees h a p) (hr : Sees h p b)
    (turn : ((h b : ℤ) - h p) * ((p : ℤ) - a) <
      ((h p : ℤ) - h a) * ((b : ℤ) - p)) : IsVisibilityCut h p := by
  have apz : (a : ℤ) < p := by exact_mod_cast ap
  have pbz : (p : ℤ) < b := by exact_mod_cast pb
  refine cut_of_support_line h p ((p : ℤ)-a) ((h p : ℤ)-h a) (by omega) ?_ ?_
  · intro i ip
    have hbound := chord_below ap hl (ha i) ip.le
    nlinarith only [hbound]
  · intro j pj
    have pJz : (p : ℤ) < j := by exact_mod_cast pj
    have hboundRaw := chord_below pb hr pj.le (hb j)
    have hbound : ((b : ℤ)-p) * ((h j : ℤ)-h p) ≤ ((h b : ℤ)-h p) * ((j : ℤ)-p) := by
      nlinarith only [hboundRaw]
    have hscale := mul_le_mul_of_nonneg_left hbound (show 0 ≤ (p : ℤ) - a by omega)
    have hstrict := mul_lt_mul_of_pos_right turn (show 0 < (j : ℤ) - p by omega)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (b : ℤ)-p by omega)
    nlinarith only [hscale,hstrict]

/-- A change at an extreme boundary point is irrelevant for pairs avoiding it.
The hypothesis on its incident pairs is therefore exactly the extra requirement
needed to preserve the entire visibility graph, hence all degrees. -/
theorem sees_iff_of_boundary_incidence {n : ℕ} (f g : Fin n → ℕ) (p : Fin n)
    (extreme : (∀ j, p ≤ j) ∨ (∀ j, j ≤ p))
    (same : ∀ j, j ≠ p → f j = g j)
    (inc : ∀ j, j ≠ p → (Sees f p j ↔ Sees g p j)) (i j : Fin n) :
    Sees f i j ↔ Sees g i j := by
  by_cases hi : i = p
  · subst i
    by_cases hj : j = p
    · subst j
      exact ⟨fun hf => (hf.1 rfl).elim, fun hg => (hg.1 rfl).elim⟩
    · exact inc j hj
  by_cases hj : j = p
  · subst j
    exact ⟨fun hf => sees_symm ((inc i hi).1 (sees_symm hf)),
      fun hg => sees_symm ((inc i hi).2 (sees_symm hg))⟩
  have hmid (k : Fin n) (hk : (i < k ∧ k < j) ∨ (j < k ∧ k < i)) : k ≠ p := by
    intro kp
    subst k
    rcases extreme with hmin | hmax
    · rcases hk with e | e
      · exact (not_lt_of_ge (hmin i)) e.1
      · exact (not_lt_of_ge (hmin j)) e.1
    · rcases hk with e | e
      · exact (not_lt_of_ge (hmax j)) e.2
      · exact (not_lt_of_ge (hmax i)) e.2
  constructor
  · intro hf
    refine ⟨hf.1, fun k hk => ?_⟩
    rw [← same i hi, ← same j hj, ← same k (hmid k hk)]
    exact hf.2 k hk
  · intro hg
    refine ⟨hg.1, fun k hk => ?_⟩
    rw [same i hi, same j hj, same k (hmid k hk)]
    exact hg.2 k hk

theorem degree_eq_of_boundary_incidence {n : ℕ} (f g : Fin n → ℕ) (p : Fin n)
    (extreme : (∀ j, p ≤ j) ∨ (∀ j, j ≤ p))
    (same : ∀ j, j ≠ p → f j = g j)
    (inc : ∀ j, j ≠ p → (Sees f p j ↔ Sees g p j)) (i : Fin n) :
    deg f i = deg g i :=
  Nat.card_congr
    { toFun := fun j => ⟨j.val, (sees_iff_of_boundary_incidence f g p extreme same inc i j.val).1 j.property⟩
      invFun := fun j => ⟨j.val, (sees_iff_of_boundary_incidence f g p extreme same inc i j.val).2 j.property⟩
      left_inv := fun j => Subtype.ext rfl
      right_inv := fun j => Subtype.ext rfl }

end SkylineCut
