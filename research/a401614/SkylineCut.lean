import OMAStatements.S_oeis_a401614

namespace SkylineCut
open OMA.S_oeis_a401614
open scoped BigOperators

theorem sees_symm {n : ℕ} {h : Fin n → ℕ} {i j : Fin n}
    (v : Sees h i j) : Sees h j i := by
  refine ⟨v.1.symm, fun k hk => ?_⟩
  have b := v.2 k hk.symm
  rw [abs_sub_comm (j : ℤ) i, abs_sub_comm (j : ℤ) k,
    abs_sub_comm (k : ℤ) i] at b
  linarith

theorem blocks_of_strict_chord {n : ℕ} {h : Fin n → ℕ} {i p j : Fin n}
    (hip : i < p) (hpj : p < j)
    (hc : ((h j : ℤ) - h p) * ((p : ℤ) - i) <
      ((h p : ℤ) - h i) * ((j : ℤ) - p)) : ¬ Sees h i j := by
  intro hv
  have hi : (i : ℤ) < p := by exact_mod_cast hip
  have hj : (p : ℤ) < j := by exact_mod_cast hpj
  have hv' := hv.2 p (Or.inl ⟨hip, hpj⟩)
  rw [abs_of_nonneg (show 0 ≤ (j : ℤ) - i by omega),
    abs_of_nonneg (show 0 ≤ (j : ℤ) - p by omega),
    abs_of_nonneg (show 0 ≤ (p : ℤ) - i by omega)] at hv'
  nlinarith only [hv', hc]

def IsVisibilityCut {n : ℕ} (h : Fin n → ℕ) (p : Fin n) : Prop :=
  ∀ ⦃i j⦄, i < p → p < j → ¬ Sees h i j

theorem cut_of_support_line {n : ℕ} (h : Fin n → ℕ) (p : Fin n)
    (D M : ℤ) (hD : 0 < D)
    (hL : ∀ i, i < p → D * ((h i : ℤ) - h p) ≤ M * ((i : ℤ) - p))
    (hR : ∀ j, p < j → D * ((h j : ℤ) - h p) < M * ((j : ℤ) - p)) :
    IsVisibilityCut h p := by
  intro i j hip hpj
  have hi : (i : ℤ) < p := by exact_mod_cast hip
  have hj : (p : ℤ) < j := by exact_mod_cast hpj
  have tL := mul_le_mul_of_nonneg_right (hL i hip)
    (show 0 ≤ (j : ℤ) - p by omega)
  have tR := mul_lt_mul_of_pos_right (hR j hpj)
    (show 0 < (p : ℤ) - i by omega)
  apply blocks_of_strict_chord hip hpj
  apply lt_of_mul_lt_mul_left _ hD.le
  nlinarith only [tL, tR]

def blockEmb {n a l : ℕ} (hb : a + l ≤ n) (i : Fin l) : Fin n :=
  ⟨a + i.val, by have := i.isLt; omega⟩

def block {n a l : ℕ} (h : Fin n → ℕ) (hb : a + l ≤ n) : Fin l → ℕ :=
  fun i => h (blockEmb hb i)

@[simp] theorem blockEmb_val {n a l : ℕ} (hb : a+l ≤ n) (i : Fin l) :
    (blockEmb hb i).val = a + i.val := rfl

theorem blockEmb_inj {n a l : ℕ} (hb : a+l ≤ n) :
    Function.Injective (blockEmb hb) := by
  intro i j hij
  have h := congrArg Fin.val hij
  simp only [blockEmb_val] at h
  exact Fin.ext (by omega)

theorem blockEmb_lt {n a l : ℕ} (hb : a+l ≤ n) (i j : Fin l) :
    blockEmb hb i < blockEmb hb j ↔ i < j := by
  change a+i.val < a+j.val ↔ i.val < j.val
  omega

@[simp] theorem blockEmb_diff {n a l : ℕ} (hb : a+l ≤ n) (i j : Fin l) :
    ((blockEmb hb i : Fin n) : ℤ) - (blockEmb hb j : Fin n) = (i : ℤ) - j := by
  change ((a+i.val : ℕ) : ℤ) - ((a+j.val : ℕ) : ℤ) = (i : ℤ) - j
  push_cast
  ring

theorem sees_block_iff {n a l : ℕ} (h : Fin n → ℕ) (hb : a+l ≤ n) (i j : Fin l) :
    Sees (block h hb) i j ↔ Sees h (blockEmb hb i) (blockEmb hb j) := by
  constructor
  · rintro ⟨hne, hvis⟩
    refine ⟨fun e => hne (blockEmb_inj hb e), fun k hk => ?_⟩
    have ka : a ≤ k.val := by
      rcases hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · change a+i.val < k.val at h₁; omega
      · change a+j.val < k.val at h₁; omega
    have kl : k.val - a < l := by
      rcases hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · change k.val < a+j.val at h₂
        have := j.isLt; omega
      · change k.val < a+i.val at h₂
        have := i.isLt; omega
    let k' : Fin l := ⟨k.val - a, kl⟩
    have eq : blockEmb hb k' = k := Fin.ext (by simp [k']; omega)
    rw [← eq] at hk ⊢
    have hv := hvis k' (by simpa only [blockEmb_lt] using hk)
    simpa only [blockEmb_diff, block] using hv
  · rintro ⟨hne, h⟩
    refine ⟨fun e => hne (congrArg (blockEmb hb) e), fun k hk => ?_⟩
    have hv := h (blockEmb hb k) (by simpa only [blockEmb_lt] using hk)
    simpa only [blockEmb_diff, block] using hv

noncomputable def deg {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : ℕ :=
  Nat.card {j : Fin n // Sees h i j}

noncomputable def degIn {n : ℕ} (h : Fin n → ℕ) (i : Fin n) (P : Fin n → Prop) : ℕ :=
  Nat.card {j : Fin n // Sees h i j ∧ P j}

theorem degIn_eq_of_iff {n : ℕ} (h : Fin n → ℕ) (i : Fin n)
    {P Q : Fin n → Prop} (hp : ∀ j, Sees h i j → (P j ↔ Q j)) :
    degIn h i P = degIn h i Q :=
  Nat.card_congr
    { toFun := fun j => ⟨j.val,j.property.1,(hp j.val j.property.1).1 j.property.2⟩
      invFun := fun j => ⟨j.val,j.property.1,(hp j.val j.property.1).2 j.property.2⟩
      left_inv := fun j => Subtype.ext rfl
      right_inv := fun j => Subtype.ext rfl }

theorem deg_eq_degIn {n : ℕ} (h : Fin n → ℕ) (i : Fin n)
    {P : Fin n → Prop} (hp : ∀ j, Sees h i j → P j) : deg h i = degIn h i P :=
  Nat.card_congr
    { toFun := fun j => ⟨j.val,j.property,hp j.val j.property⟩
      invFun := fun j => ⟨j.val,j.property.1⟩
      left_inv := fun j => Subtype.ext rfl
      right_inv := fun j => Subtype.ext rfl }

theorem degIn_block {n a l : ℕ} (h : Fin n → ℕ) (hb : a+l ≤ n) (i : Fin l) :
    deg (block h hb) i =
      degIn h (blockEmb hb i) (fun j => a ≤ j.val ∧ j.val < a+l) := by
  let f := blockEmb hb
  apply Nat.card_congr
  refine
    { toFun := fun j => ⟨f j.val, (sees_block_iff h hb i j.val).1 j.property, ?_⟩
      invFun := fun j => ?_
      left_inv := ?_
      right_inv := ?_ }
  · change a ≤ a+j.val.val ∧ a+j.val.val < a+l
    have := j.val.isLt
    omega
  · let j' : Fin l := ⟨j.val.val - a, by have := j.property.2; omega⟩
    have eq : f j' = j.val := Fin.ext (by
      change a + (j.val.val - a) = j.val.val
      have := j.property.2.1
      omega)
    refine ⟨j', (sees_block_iff h hb i j').2 ?_⟩
    change Sees h (blockEmb hb i) (f j')
    rw [eq]
    exact j.property.1
  · intro j
    apply Subtype.ext
    apply Fin.ext
    change a + j.val.val - a = j.val.val
    omega
  · intro j
    apply Subtype.ext
    apply Fin.ext
    change a + (j.val.val - a) = j.val.val
    have h := j.property.2.1
    omega

theorem degree_left_of_cut {n : ℕ} (h : Fin n → ℕ) (p i : Fin n)
    (hc : IsVisibilityCut h p) (hi : i < p) :
    deg h i = degIn h i (fun j => j ≤ p) :=
  deg_eq_degIn h i fun j v => le_of_not_gt fun hpj => hc hi hpj v

theorem degree_right_of_cut {n : ℕ} (h : Fin n → ℕ) (p i : Fin n)
    (hc : IsVisibilityCut h p) (hi : p < i) :
    deg h i = degIn h i (fun j => p ≤ j) :=
  deg_eq_degIn h i fun j v => le_of_not_gt fun hjp => hc hjp hi (sees_symm v)

theorem degree_cut_add {n : ℕ} (h : Fin n → ℕ) (p : Fin n) :
    deg h p =
      degIn h p (fun j => j ≤ p) + degIn h p (fun j => p ≤ j) := by
  classical
  let U := {j : Fin n // Sees h p j}
  let L := {j : Fin n // Sees h p j ∧ j ≤ p}
  let R := {j : Fin n // Sees h p j ∧ p ≤ j}
  let P : U → Prop := fun j => j.val ≤ p
  have eL : {j : U // P j} ≃ L :=
    { toFun := fun j => ⟨j.val.val,j.val.property,j.property⟩
      invFun := fun j => ⟨⟨j.val,j.property.1⟩,j.property.2⟩
      left_inv := fun j => Subtype.ext rfl
      right_inv := fun j => Subtype.ext rfl }
  have eR : {j : U // ¬ P j} ≃ R :=
    { toFun := fun j => ⟨j.val.val,j.val.property,le_of_lt (lt_of_not_ge j.property)⟩
      invFun := fun j => ⟨⟨j.val,j.property.1⟩, fun hj => j.property.1.1 (le_antisymm j.property.2 hj)⟩
      left_inv := fun j => Subtype.ext rfl
      right_inv := fun j => Subtype.ext rfl }
  let E : U ≃ L ⊕ R := (Equiv.sumCompl P).symm.trans (Equiv.sumCongr eL eR)
  change Nat.card U = Nat.card L + Nat.card R
  simpa only [Nat.card_sum] using (Nat.card_congr E)

/-- Exact gluing criterion for the values present in the global skyline. -/
theorem valid_iff_degree_cut {n : ℕ} (h : Fin n → ℕ) (p : Fin n)
    (hc : IsVisibilityCut h p) :
    Valid h ↔
      (∀ i, i < p → degIn h i (fun j => j ≤ p) = h i) ∧
      (∀ i, p < i → degIn h i (fun j => p ≤ j) = h i) ∧
      degIn h p (fun j => j ≤ p) + degIn h p (fun j => p ≤ j) = h p := by
  constructor
  · intro hv
    exact ⟨fun i hi => (degree_left_of_cut h p i hc hi).symm.trans (hv i),
      fun i hi => (degree_right_of_cut h p i hc hi).symm.trans (hv i),
      (degree_cut_add h p).symm.trans (hv p)⟩
  · rintro ⟨hL,hR,hp⟩ i
    rcases lt_trichotomy i p with hi | rfl | hi
    · exact (degree_left_of_cut h p i hc hi).trans (hL i hi)
    · exact (degree_cut_add h i).trans hp
    · exact (degree_right_of_cut h p i hc hi).trans (hR i hi)

end SkylineCut
