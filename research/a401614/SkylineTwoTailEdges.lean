import SkylineTwoTailGeometry

namespace SkylineTwoTail
open OMA.S_oeis_a401614 SkylineCut

def LeftW (k : ℕ) (i : Fin (N k)) : Prop := 0 < i.val ∧ i.val < 2*k+3

theorem W_bounds {k : ℕ} {i : Fin (N k)} (hi : LeftW k i) :
    k+2 ≤ roof k i ∧ roof k i ≤ k+3 := by
  rw [roof_W_left k i hi.1 hi.2]; split <;> omega

theorem W_high_iff {k : ℕ} {i : Fin (N k)} (hi : LeftW k i) :
    roof k i = k+3 ↔ i.val=k+1 ∨ i.val=k+2 := by
  rw [roof_W_left k i hi.1 hi.2]
  by_cases e : i.val=k+1 ∨ i.val=k+2 <;> simp [e] <;> omega

theorem W_low_of_not_high {k : ℕ} {i : Fin (N k)} (hi : LeftW k i)
    (hn : i.val ≠ k+1 ∧ i.val ≠ k+2) : roof k i=k+2 := by
  rw [roof_W_left k i hi.1 hi.2]; simp [hn]

theorem A_sees_W (k : ℕ) {i : Fin (N k)} (hi : LeftW k i) : Sees (roof k) (A k) i := by
  have Ai : A k < i := hi.1
  by_cases hhigh : roof k i=k+3
  · apply sees_ordered_of_min Ai
    intro x ax xi
    have wx : LeftW k x := ⟨ax,lt_trans xi hi.2⟩
    have hb := (W_bounds wx).2
    rw [roof_A,hhigh]
    dsimp [top]; omega
  · have low : roof k i=k+2 := by have := W_bounds hi; omega
    refine sees_from_tall_cap Ai.ne ?_ ?_
    · rw [roof_A,low]; dsimp [top]; omega
    · intro x hx
      have hxi : A k < x ∧ x < i :=
        hx.resolve_right (fun z => (not_lt_of_ge Ai.le) (z.1.trans z.2))
      have wx : LeftW k x := ⟨hxi.1,lt_trans hxi.2 hi.2⟩
      have bounds := W_bounds wx
      by_cases hx' : roof k x=k+3
      · right
        refine ⟨by omega,?_⟩
        have wh := (W_high_iff wx).1 hx'
        change |(x.val : ℤ)-(0 : ℕ)| ≤ (roof k i : ℤ)
        rw [abs_of_nonneg (by omega : 0 ≤ (x.val : ℤ)-(0:ℕ)),low]
        omega
      · left; omega

theorem B_sees_W (k : ℕ) {i : Fin (N k)} (hi : LeftW k i) : Sees (roof k) (B k) i := by
  have iB : i < B k := hi.2
  by_cases hhigh : roof k i=k+3
  · apply sees_symm
    apply sees_ordered_of_min iB
    intro x ix xb
    have wx : LeftW k x := ⟨lt_trans hi.1 ix,xb⟩
    have hb := (W_bounds wx).2
    rw [roof_B,hhigh]
    dsimp [peak]; omega
  · have low : roof k i=k+2 := by have := W_bounds hi; omega
    refine sees_from_tall_cap iB.ne.symm ?_ ?_
    · rw [roof_B,low]; dsimp [peak]; omega
    · intro x hx
      have hxi : i < x ∧ x < B k :=
        hx.resolve_left (fun z => (not_lt_of_ge iB.le) (z.1.trans z.2))
      have wx : LeftW k x := ⟨lt_trans hi.1 hxi.1,hxi.2⟩
      have bounds := W_bounds wx
      by_cases hx' : roof k x=k+3
      · right
        refine ⟨by omega,?_⟩
        have wh := (W_high_iff wx).1 hx'
        have hz : (x.val : ℤ) ≤ ((2*k+3 : ℕ) : ℤ) := by
          exact_mod_cast hxi.2.le
        change |(x.val : ℤ)-((2*k+3 : ℕ) : ℤ)| ≤ (roof k i : ℤ)
        rw [abs_of_nonpos (by omega : (x.val : ℤ)-((2*k+3 : ℕ) : ℤ) ≤ 0),low]
        omega
      · left; omega

theorem A_sees_B (k : ℕ) : Sees (roof k) (A k) (B k) := by
  apply sees_ordered_of_min (show A k < B k by change 0 < 2*k+3; omega)
  intro x ax xb
  have hb := (W_bounds (show LeftW k x from ⟨ax,xb⟩)).2
  rw [roof_A,roof_B]
  dsimp [top,peak]; omega

theorem A_sees_D (k : ℕ) : Sees (roof k) (A k) (D k) := by
  apply sees_ordered_of_min (show A k < D k by change 0 < 2*k+5; omega)
  intro x ax xd
  have x8 : x.val < 4*k+8 := by have u : x.val < 2*k+5 := xd; omega
  have hlow := roof_core_low k x ax x8
  rw [roof_A,roof_D]
  dsimp [top,peak] at *; omega

theorem A_sees_E (k : ℕ) : Sees (roof k) (A k) (E k) := by
  apply sees_ordered_of_min (show A k < E k by change 0 < 4*k+8; omega)
  intro x ax xe
  have hlow := roof_core_low k x ax xe
  rw [roof_A,roof_E]
  dsimp [top,peak] at *; omega

theorem B_sees_D (k : ℕ) : Sees (roof k) (B k) (D k) := by
  apply sees_ordered_of_min (show B k < D k by change 2*k+3 < 2*k+5; omega)
  intro x bx xd
  have bx' : 2*k+3 < x.val := bx
  have xd' : x.val < 2*k+5 := xd
  have hlow := roof_core_low k x (by omega) (by omega)
  rw [roof_B,roof_D]; exact ⟨hlow,hlow⟩

theorem B_sees_E (k : ℕ) : Sees (roof k) (B k) (E k) := by
  apply sees_ordered_of_min (show B k < E k by change 2*k+3 < 4*k+8; omega)
  intro x bx xe
  have bx' : 2*k+3 < x.val := bx
  have hlow := roof_core_low k x (by omega) xe
  rw [roof_B,roof_E]
  dsimp [top,peak] at *; omega

theorem B_sees_C (k : ℕ) : Sees (roof k) (B k) (C k) :=
  sees_adjacent _ (by simp)

theorem C_sees_D (k : ℕ) : Sees (roof k) (C k) (D k) :=
  sees_adjacent _ (by simp)

/-- A one-unit higher remote endpoint remains blocked if its horizontal gap
beyond the pivot exceeds the gap from the strictly lower near endpoint. -/
theorem blocked_at_rising_one {n : ℕ} {h : Fin n → ℕ} {i b j : Fin n}
    (ib : i < b) (bj : b < j) (low : h i < h b) (one : h j=h b+1)
    (gap : (b : ℤ)-i < (j : ℤ)-b) : ¬ Sees h i j := by
  apply blocks_of_strict_chord ib bj
  have bz : (b : ℤ) < j := by exact_mod_cast bj
  have lowz : (h i : ℤ) < h b := by exact_mod_cast low
  have onez : (h j : ℤ) = (h b : ℤ)+1 := by exact_mod_cast one
  rw [onez]
  have aux := mul_le_mul_of_nonneg_right (show 1 ≤ (h b : ℤ)-h i by omega)
    (show 0 ≤ (j : ℤ)-b by omega)
  nlinarith only [gap,aux]

theorem W_not_after_B (k : ℕ) {i j : Fin (N k)} (hi : LeftW k i) (hj : B k < j) :
    ¬ Sees (roof k) i j := by
  have iB : i < B k := hi.2
  have jv : 2*k+3 < j.val := hj
  have low : roof k i < roof k (B k) := by
    rw [roof_B]; have := (W_bounds hi).2; dsimp [peak]; omega
  by_cases e : j=E k
  · subst j
    refine blocked_at_rising_one iB hj low ?_ ?_
    · rw [roof_E,roof_B]
    · change ((2*k+3 : ℕ) : ℤ)-i.val <
        ((4*k+8 : ℕ) : ℤ)-((2*k+3 : ℕ) : ℤ)
      omega
  · have bound : j.val < 4*k+8 := by
      have jn : j.val < 4*k+9 := j.isLt
      have ee : j.val ≠ 4*k+8 := fun f => e (Fin.ext f)
      omega
    have hp := roof_core_low k j (by omega) bound
    rw [← roof_B] at hp
    exact blocked_by_taller_between iB hj low.le hp (Or.inl low)

theorem C_not_after_D (k : ℕ) {j : Fin (N k)} (dj : D k < j) :
    ¬ Sees (roof k) (C k) j := by
  have cd : C k < D k := by change 2*k+4 < 2*k+5; omega
  have jv : 2*k+5 < j.val := dj
  have low : roof k (C k) < roof k (D k) := by rw [roof_C,roof_D]; dsimp [peak]; omega
  by_cases e : j=E k
  · subst j
    refine blocked_at_rising_one cd dj low ?_ ?_
    · rw [roof_E,roof_D]
    · change ((2*k+5 : ℕ) : ℤ)-((2*k+4 : ℕ) : ℤ) <
        ((4*k+8 : ℕ) : ℤ)-((2*k+5 : ℕ) : ℤ)
      omega
  · have bound : j.val < 4*k+8 := by
      have jn : j.val < 4*k+9 := j.isLt
      have ee : j.val ≠ 4*k+8 := fun f => e (Fin.ext f)
      omega
    have hp := roof_core_low k j (by omega) bound
    rw [← roof_D] at hp
    exact blocked_by_taller_between cd dj low.le hp (Or.inl low)

theorem B_not_right_W (k : ℕ) {j : Fin (N k)} (dj : D k < j) (je : j < E k) :
    ¬ Sees (roof k) (B k) j := by
  have bd : B k < D k := by change 2*k+3 < 2*k+5; omega
  have jv : 2*k+5 < j.val := dj
  have lt : roof k j < roof k (D k) := by
    rw [roof_W_right k j dj je,roof_D]
    split <;> dsimp [peak] <;> omega
  have el : roof k (B k) ≤ roof k (D k) := by rw [roof_B,roof_D]
  exact blocked_by_taller_between bd dj el lt.le (Or.inr lt)

theorem sees_W_ordered (k : ℕ) {i j : Fin (N k)} (wi : LeftW k i) (wj : LeftW k j)
    (ij : i < j) :
    Sees (roof k) i j ↔ (j.val ≤ k+1 ∨ k+2 ≤ i.val ∨ (i=U k ∧ j=V k)) := by
  have lv : i.val < j.val := ij
  constructor
  · intro seen
    by_cases hL : j.val ≤ k+1
    · exact Or.inl hL
    by_cases hR : k+2 ≤ i.val
    · exact Or.inr (Or.inl hR)
    have iU : i.val ≤ k+1 := by omega
    have jV : k+2 ≤ j.val := by omega
    have Uj : U k < j := by change k+1 < j.val; omega
    have iV : i < V k := by change i.val < k+2; omega
    have wU : LeftW k (U k) := by constructor <;> simp <;> omega
    have wV : LeftW k (V k) := by constructor <;> simp <;> omega
    have uH : roof k (U k)=k+3 := (W_high_iff wU).2 (by simp)
    have vH : roof k (V k)=k+3 := (W_high_iff wV).2 (by simp)
    have ei : i=U k := by
      by_contra! he
      have nv : i.val ≠ k+1 := fun e => he (Fin.ext e)
      have iu : i < U k := by change i.val < k+1; omega
      have lo := W_low_of_not_high wi ⟨nv,by omega⟩
      have hl : roof k i < roof k (U k) := by rw [lo,uH]; omega
      have hle : roof k j ≤ roof k (U k) := by rw [uH]; exact (W_bounds wj).2
      exact blocked_by_taller_between iu Uj hl.le hle (Or.inl hl) seen
    have ej : j=V k := by
      by_contra! he
      have nv : j.val ≠ k+2 := fun e => he (Fin.ext e)
      have vj : V k < j := by change k+2 < j.val; omega
      have lo := W_low_of_not_high wj ⟨by omega,nv⟩
      have hl : roof k j < roof k (V k) := by rw [lo,vH]; omega
      have hle : roof k i ≤ roof k (V k) := by rw [vH]; exact (W_bounds wi).2
      exact blocked_by_taller_between iV vj hle hl.le (Or.inr hl) seen
    exact Or.inr (Or.inr ⟨ei,ej⟩)
  · rintro (hL|hR|⟨rfl,rfl⟩)
    · apply sees_ordered_of_min ij
      intro x ix xj
      have e₁ : i.val < x.val := ix
      have e₂ : x.val < j.val := xj
      have wx : LeftW k x := ⟨by have := wi.1; omega,by have := wj.2; omega⟩
      rw [W_low_of_not_high wx ⟨by omega,by omega⟩]
      exact ⟨(W_bounds wi).1,(W_bounds wj).1⟩
    · apply sees_ordered_of_min ij
      intro x ix xj
      have e₁ : i.val < x.val := ix
      have e₂ : x.val < j.val := xj
      have wx : LeftW k x := ⟨by have := wi.1; omega,by have := wj.2; omega⟩
      rw [W_low_of_not_high wx ⟨by omega,by omega⟩]
      exact ⟨(W_bounds wi).1,(W_bounds wj).1⟩
    · exact sees_adjacent _ (by simp)

end SkylineTwoTail
