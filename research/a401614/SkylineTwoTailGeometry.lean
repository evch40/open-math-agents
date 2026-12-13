import SkylineRestricted

namespace SkylineTwoTail
open OMA.S_oeis_a401614 SkylineCut

abbrev N (k : ℕ) := 4*k+9
abbrev m (k : ℕ) := 2*k+2
abbrev peak (k : ℕ) := 2*k+6
abbrev top (k : ℕ) := 2*k+7

def roof (k : ℕ) (i : Fin (N k)) : ℕ :=
  if i.val=0 ∨ i.val=4*k+8 then top k
  else if i.val=2*k+3 ∨ i.val=2*k+5 then peak k
  else if i.val=2*k+4 then 2
  else if (i.val=k+1 ∨ i.val=k+2) ∨ (i.val=3*k+6 ∨ i.val=3*k+7) then k+3
  else k+2

def A (k : ℕ) : Fin (N k) := ⟨0,by dsimp [N]; omega⟩
def B (k : ℕ) : Fin (N k) := ⟨2*k+3,by dsimp [N]; omega⟩
def C (k : ℕ) : Fin (N k) := ⟨2*k+4,by dsimp [N]; omega⟩
def D (k : ℕ) : Fin (N k) := ⟨2*k+5,by dsimp [N]; omega⟩
def E (k : ℕ) : Fin (N k) := ⟨4*k+8,by dsimp [N]; omega⟩
def U (k : ℕ) : Fin (N k) := ⟨k+1,by dsimp [N]; omega⟩
def V (k : ℕ) : Fin (N k) := ⟨k+2,by dsimp [N]; omega⟩

@[simp] theorem val_A (k : ℕ) : (A k).val=0 := rfl
@[simp] theorem val_B (k : ℕ) : (B k).val=2*k+3 := rfl
@[simp] theorem val_C (k : ℕ) : (C k).val=2*k+4 := rfl
@[simp] theorem val_D (k : ℕ) : (D k).val=2*k+5 := rfl
@[simp] theorem val_E (k : ℕ) : (E k).val=4*k+8 := rfl
@[simp] theorem val_U (k : ℕ) : (U k).val=k+1 := rfl
@[simp] theorem val_V (k : ℕ) : (V k).val=k+2 := rfl

theorem roof_A (k : ℕ) : roof k (A k)=top k := by simp [roof]
theorem roof_B (k : ℕ) : roof k (B k)=peak k := by
  unfold roof
  rw [val_B, if_neg (by omega : ¬ (2*k+3=0 ∨ 2*k+3=4*k+8)), if_pos (Or.inl rfl)]
theorem roof_C (k : ℕ) : roof k (C k)=2 := by
  unfold roof
  rw [val_C, if_neg (by omega : ¬ (2*k+4=0 ∨ 2*k+4=4*k+8)),
    if_neg (by omega : ¬ (2*k+4=2*k+3 ∨ 2*k+4=2*k+5)), if_pos rfl]
theorem roof_D (k : ℕ) : roof k (D k)=peak k := by
  unfold roof
  rw [val_D, if_neg (by omega : ¬ (2*k+5=0 ∨ 2*k+5=4*k+8)), if_pos (Or.inr rfl)]
theorem roof_E (k : ℕ) : roof k (E k)=top k := by simp [roof]

theorem roof_W_left (k : ℕ) (i : Fin (N k)) (hi : 0 < i.val) (hb : i.val < 2*k+3) :
    roof k i = if i.val=k+1 ∨ i.val=k+2 then k+3 else k+2 := by
  unfold roof
  split_ifs <;> (try dsimp [peak,top] at *) <;> omega

theorem roof_W_right (k : ℕ) (i : Fin (N k)) (hi : 2*k+5 < i.val) (hb : i.val < 4*k+8) :
    roof k i = if i.val=3*k+6 ∨ i.val=3*k+7 then k+3 else k+2 := by
  unfold roof
  split_ifs <;> (try dsimp [peak,top] at *) <;> omega

theorem roof_core_low (k : ℕ) (i : Fin (N k)) (hi : 0 < i.val) (ht : i.val < 4*k+8) :
    roof k i ≤ peak k := by
  unfold roof
  split_ifs <;> (try dsimp [peak,top] at *) <;> omega

theorem roof_reflect (k : ℕ) (i : Fin (N k)) : roof k i.rev = roof k i := by
  have hi : i.val < 4*k+9 := i.isLt
  have hval : i.rev.val=4*k+8-i.val := by rw [Fin.val_rev]; dsimp [N]; omega
  have eA : (4*k+8-i.val=0 ∨ 4*k+8-i.val=4*k+8) ↔ (i.val=0 ∨ i.val=4*k+8) := by omega
  have eB : (4*k+8-i.val=2*k+3 ∨ 4*k+8-i.val=2*k+5) ↔
      (i.val=2*k+3 ∨ i.val=2*k+5) := by omega
  have eC : (4*k+8-i.val=2*k+4) ↔ (i.val=2*k+4) := by omega
  have eW : ((4*k+8-i.val=k+1 ∨ 4*k+8-i.val=k+2) ∨
      (4*k+8-i.val=3*k+6 ∨ 4*k+8-i.val=3*k+7)) ↔
      ((i.val=k+1 ∨ i.val=k+2) ∨ (i.val=3*k+6 ∨ i.val=3*k+7)) := by omega
  simp only [roof,hval,eA,eB,eC,eW]

@[simp] theorem rev_A (k : ℕ) : (A k).rev = E k := Fin.ext (by rw [Fin.val_rev,val_A,val_E]; dsimp [N] <;> omega)
@[simp] theorem rev_B (k : ℕ) : (B k).rev = D k := Fin.ext (by rw [Fin.val_rev,val_B,val_D]; dsimp [N] <;> omega)
@[simp] theorem rev_C (k : ℕ) : (C k).rev = C k := Fin.ext (by rw [Fin.val_rev,val_C]; dsimp [N] <;> omega)
@[simp] theorem rev_D (k : ℕ) : (D k).rev = B k := Fin.ext (by rw [Fin.val_rev,val_D,val_B]; dsimp [N] <;> omega)
@[simp] theorem rev_E (k : ℕ) : (E k).rev = A k := Fin.ext (by rw [Fin.val_rev,val_E,val_A]; dsimp [N] <;> omega)

theorem roof_sees_reflect (k : ℕ) (i j : Fin (N k)) :
    Sees (roof k) i.rev j.rev ↔ Sees (roof k) i j := by
  rw [← sees_reverse]
  have h : reverse (roof k) = roof k := funext (roof_reflect k)
  rw [h]

theorem sees_ordered_of_min {n : ℕ} {h : Fin n → ℕ} {i j : Fin n}
    (ij : i < j) (hmin : ∀ x, i < x → x < j → h x ≤ h i ∧ h x ≤ h j) : Sees h i j := by
  refine ⟨ij.ne,fun x hbetween => ?_⟩
  have ixj : i < x ∧ x < j := hbetween.resolve_right (fun e => (not_lt_of_ge ij.le) (e.1.trans e.2))
  have ix : (i : ℤ) < x := by exact_mod_cast ixj.1
  have xj : (x : ℤ) < j := by exact_mod_cast ixj.2
  rw [abs_of_nonneg (show 0≤(j : ℤ)-i by omega),
    abs_of_nonneg (show 0≤(j : ℤ)-x by omega),
    abs_of_nonneg (show 0≤(x : ℤ)-i by omega)]
  have b := hmin x ixj.1 ixj.2
  have b₁ : (h x : ℤ) ≤ h i := by exact_mod_cast b.1
  have b₂ : (h x : ℤ) ≤ h j := by exact_mod_cast b.2
  calc
    _ = (h x : ℤ)*((j : ℤ)-x)+(h x : ℤ)*((x : ℤ)-i) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right b₁ (by omega))
      (mul_le_mul_of_nonneg_right b₂ (by omega))

theorem blocked_by_taller_between {n : ℕ} {h : Fin n → ℕ} {i p j : Fin n}
    (ip : i < p) (pj : p < j) (leI : h i≤h p) (leJ : h j≤h p)
    (strict : h i < h p ∨ h j < h p) : ¬ Sees h i j := by
  apply blocks_of_strict_chord ip pj
  have iz : (i : ℤ) < p := by exact_mod_cast ip
  have jz : (p : ℤ) < j := by exact_mod_cast pj
  have hi : (h i : ℤ)≤h p := by exact_mod_cast leI
  have hj : (h j : ℤ)≤h p := by exact_mod_cast leJ
  rcases strict with l|r
  · have lz : (h i : ℤ) < h p := by exact_mod_cast l
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hj) (by omega)).trans_lt
      (mul_pos (sub_pos.mpr lz) (by omega))
  · have rz : (h j : ℤ) < h p := by exact_mod_cast r
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr rz) (by omega)).trans_le
      (mul_nonneg (sub_nonneg.mpr hi) (by omega))

/-- A high cap sees a roof w if higher intervening roofs rise by only one
and are at distance no more than w from the cap. -/
theorem sees_from_tall_cap {n : ℕ} {h : Fin n → ℕ} {i j : Fin n} (hne : i≠j)
    (cap : 2*h j+2 ≤ h i)
    (inside : ∀ x, (i < x ∧ x < j ∨ j < x ∧ x < i) →
      h x≤h j ∨ (h x≤h j+1 ∧ |(x : ℤ)-i|≤(h j : ℤ))) : Sees h i j := by
  refine ⟨hne, fun x hx => ?_⟩
  let a := |(j : ℤ)-x|
  let b := |(x : ℤ)-i|
  have apos : 1≤a := by
    have xj : (x : ℤ) ≠ j := by
      intro e
      have ee : x=j := Fin.ext (by exact_mod_cast e)
      subst x
      simp at hx
    have z : (j : ℤ)-x ≠ 0 := sub_ne_zero.mpr xj.symm
    exact Int.add_one_le_of_lt (abs_pos.mpr z)
  have b0 : 0≤b := abs_nonneg _
  have split : |(j : ℤ)-i|=a+b := by
    rcases hx with ⟨ix,xj⟩|⟨jx,xi⟩
    · have ixz : (i : ℤ) < x := by exact_mod_cast ix
      have xjz : (x : ℤ) < j := by exact_mod_cast xj
      dsimp [a,b]
      rw [abs_of_nonneg (show 0≤(j : ℤ)-i by omega),
        abs_of_nonneg (show 0≤(j : ℤ)-x by omega),
        abs_of_nonneg (show 0≤(x : ℤ)-i by omega)]
      omega
    · have jxz : (j : ℤ) < x := by exact_mod_cast jx
      have xiz : (x : ℤ) < i := by exact_mod_cast xi
      dsimp [a,b]
      rw [abs_of_nonpos (show (j : ℤ)-i≤0 by omega),
        abs_of_nonpos (show (j : ℤ)-x≤0 by omega),
        abs_of_nonpos (show (x : ℤ)-i≤0 by omega)]
      omega
  rw [split]
  change (h x : ℤ)*(a+b) ≤ (h i : ℤ)*a+(h j : ℤ)*b
  have capz : 2*(h j : ℤ)+2≤h i := by exact_mod_cast cap
  rcases inside x hx with hlow|⟨hone,hb⟩
  · have lz : (h x : ℤ)≤h j := by exact_mod_cast hlow
    have ni : (h x : ℤ)≤h i := by omega
    calc
      _ = (h x : ℤ)*a+(h x : ℤ)*b := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ni (by omega))
        (mul_le_mul_of_nonneg_right lz b0)
  · have onez : (h x : ℤ)≤(h j : ℤ)+1 := by exact_mod_cast hone
    change b≤(h j : ℤ) at hb
    have v₁ := mul_nonneg (show 0≤(h i : ℤ)-h x by omega) (show 0≤a-1 by omega)
    have v₂ := mul_nonneg (show 0≤((h j : ℤ)+1)-h x by omega) b0
    nlinarith only [v₁,v₂,hb,capz,onez]

end SkylineTwoTail
