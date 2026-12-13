import SkylineRunBound

namespace SkylineCut
open OMA.S_oeis_a401614

def reverse {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : ℕ := h i.rev

private theorem rev_diff {n : ℕ} (i j : Fin n) :
    (i.rev : ℤ) - (j.rev : ℤ) = (j : ℤ) - i := by
  change ((i.rev.val : ℕ) : ℤ) - ((j.rev.val : ℕ) : ℤ) = (j : ℤ) - i
  rw [Fin.val_rev,Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem between_rev_iff {n : ℕ} (i j k : Fin n) :
    (i.rev < k.rev ∧ k.rev < j.rev ∨ j.rev < k.rev ∧ k.rev < i.rev) ↔
    (i < k ∧ k < j ∨ j < k ∧ k < i) := by
  simp only [Fin.rev_lt_rev]
  tauto

theorem sees_reverse {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) :
    Sees (reverse h) i j ↔ Sees h i.rev j.rev := by
  constructor
  · intro v
    refine ⟨fun e => v.1 (Fin.rev_injective e),fun k hk => ?_⟩
    let t := k.rev
    have e : t.rev = k := Fin.rev_rev k
    rw [← e] at hk ⊢
    have w := v.2 t ((between_rev_iff i j t).1 hk)
    simpa only [reverse,rev_diff,abs_sub_comm] using w
  · intro v
    refine ⟨fun e => v.1 (congrArg Fin.rev e),fun k hk => ?_⟩
    have w := v.2 k.rev ((between_rev_iff i j k).2 hk)
    simpa only [reverse,rev_diff,abs_sub_comm] using w

theorem valid_reverse {n : ℕ} (h : Fin n → ℕ) (hv : Valid h) : Valid (reverse h) := by
  intro i
  have e : {j // Sees (reverse h) i j} ≃ {j // Sees h i.rev j} :=
    { toFun := fun j => ⟨j.val.rev,(sees_reverse h i j.val).1 j.property⟩
      invFun := fun j => ⟨j.val.rev,(sees_reverse h i j.val.rev).2 (by simpa only [Fin.rev_rev] using j.property)⟩
      left_inv := fun j => Subtype.ext (Fin.rev_rev j.val)
      right_inv := fun j => Subtype.ext (Fin.rev_rev j.val) }
  exact (Nat.card_congr e).trans (hv i.rev)

theorem topSites_card_reverse {n H : ℕ} (h : Fin n → ℕ) :
    (topSites H (reverse h)).card = (topSites H h).card := by
  classical
  have e : (topSites H (reverse h)).map Fin.revPerm.toEmbedding = topSites H h := by
    ext i
    simp only [Finset.mem_map_equiv,Fin.revPerm_symm,Fin.revPerm_apply,mem_topSites,reverse,Fin.rev_rev]
  rw [← e,Finset.card_map]

private theorem no_low_pair_if_preceding_top {n H : ℕ} (h : Fin n → ℕ)
    (hv : Valid h) (hm : ∀ k, h k ≤ H) (budget : H ≤ (topSites H h).card)
    {i j : Fin n} (ij : i.val+1=j.val) (hi : h i < H) (hj : h j < H)
    (precede : ∃ p : Fin n, p < i ∧ h p=H) : False := by
  classical
  let P := (topSites H h).filter fun k => k < i
  have pn : P.Nonempty := by
    obtain ⟨p,pi,hp⟩ := precede
    exact ⟨p,by simp [P,pi,hp]⟩
  let p := P.max' pn
  have pm : p ∈ P := Finset.max'_mem _ _
  have ptop : h p = H := (mem_topSites h p).1 (Finset.mem_filter.mp pm).1
  have pi : p < i := (Finset.mem_filter.mp pm).2
  let f : Fin n := ⟨p.val+1,by
    have u := i.isLt
    have v : p.val < i.val := pi
    omega⟩
  have fi : f ≤ i := by
    have v : p.val < i.val := pi
    change p.val+1 ≤ i.val
    omega
  have main (last : Fin n) (jl : j ≤ last)
      (after : ∀ k, j < k → k ≤ last → h k < H)
      (cap : last.val+1=n ∨ ∃ q : Fin n, last.val+1=q.val ∧ h q=H) : False := by
    have fj : f < j := by
      have v : f.val ≤ i.val := fi
      change f.val < j.val
      omega
    have low (k : Fin n) (fk : f ≤ k) (kl : k ≤ last) : h k < H := by
      rcases lt_or_ge k i with ki|ik
      · by_contra! h'
        have ktop : h k=H := by have := hm k; omega
        have km : k ∈ P := by simp [P,ki,ktop]
        have le : k ≤ p := Finset.le_max' _ _ km
        have e : f.val ≤ k.val := fk
        change p.val+1 ≤ k.val at e
        have e' : k.val ≤ p.val := le
        omega
      · rcases le_or_gt k j with kj|jk
        · have ik' : i.val ≤ k.val := ik
          have kj' : k.val ≤ j.val := kj
          have u : k.val=i.val ∨ k.val=j.val := by omega
          rcases u with e|e
          · have eq : k=i := Fin.ext e
            simpa [eq] using hi
          · have eq : k=j := Fin.ext e
            simpa [eq] using hj
        · exact after k jk kl
    have e := short_low_run_after_top h hv hm ptop budget (f := f) (j := last)
      (by rfl) (fj.le.trans jl) low cap
    rw [e] at jl
    exact (not_lt_of_ge jl) fj
  let Q := (topSites H h).filter fun k => j < k
  by_cases qn : Q.Nonempty
  · let q := Q.min' qn
    have qm : q ∈ Q := Finset.min'_mem _ _
    have qtop : h q=H := (mem_topSites h q).1 (Finset.mem_filter.mp qm).1
    have jq : j < q := (Finset.mem_filter.mp qm).2
    let last : Fin n := ⟨q.val-1,by have := q.isLt; omega⟩
    have jl : j ≤ last := by
      change j.val ≤ q.val-1
      have u : j.val < q.val := jq
      omega
    refine main last jl (fun k jk kl => ?_) (Or.inr ⟨q,?_,qtop⟩)
    · by_contra! h'
      have ktop : h k=H := by have := hm k; omega
      have km : k ∈ Q := by simp [Q,jk,ktop]
      have le : q ≤ k := Finset.min'_le _ _ km
      have a₁ : q.val ≤ k.val := le
      change k.val ≤ q.val-1 at kl
      have a₂ : j.val < q.val := jq
      omega
    · change q.val-1+1=q.val
      have a : j.val < q.val := jq
      omega
  · let last : Fin n := ⟨n-1,by have := j.isLt; omega⟩
    have jl : j ≤ last := by
      change j.val ≤ n-1
      have := j.isLt
      omega
    refine main last jl (fun k jk _ => ?_) (Or.inl ?_)
    · by_contra! h'
      have ktop : h k=H := by have := hm k; omega
      exact qn ⟨k,by simp [Q,jk,ktop]⟩
    · change n-1+1=n
      have := j.isLt
      omega

theorem no_adjacent_lows {n H : ℕ} (h : Fin n → ℕ) (hv : Valid h)
    (hm : ∀ k, h k ≤ H) (budget : H ≤ (topSites H h).card)
    (present : ∃ p : Fin n, h p=H)
    {i j : Fin n} (ij : i.val+1=j.val) (hi : h i < H) (hj : h j < H) : False := by
  by_cases left : ∃ p : Fin n, p < i ∧ h p=H
  · exact no_low_pair_if_preceding_top h hv hm budget ij hi hj left
  obtain ⟨q,hq⟩ := present
  have iq : i ≤ q := le_of_not_gt fun qi => left ⟨q,qi,hq⟩
  have jq : j < q := by
    have a : i.val ≤ q.val := iq
    have ne1 : q ≠ i := fun e => by rw [e] at hq; omega
    have ne2 : q ≠ j := fun e => by rw [e] at hq; omega
    have e₁ : q.val ≠ i.val := fun e => ne1 (Fin.ext e)
    have e₂ : q.val ≠ j.val := fun e => ne2 (Fin.ext e)
    change j.val < q.val
    omega
  have revAdj : j.rev.val+1=i.rev.val := by
    rw [Fin.val_rev,Fin.val_rev]
    have := i.isLt
    have := j.isLt
    omega
  have budget' : H ≤ (topSites H (reverse h)).card := by rwa [topSites_card_reverse]
  have hi' : reverse h i.rev < H := by simpa only [reverse,Fin.rev_rev] using hi
  have hj' : reverse h j.rev < H := by simpa only [reverse,Fin.rev_rev] using hj
  have qtop : reverse h q.rev = H := by simpa only [reverse,Fin.rev_rev] using hq
  exact no_low_pair_if_preceding_top (reverse h) (valid_reverse h hv)
    (fun k => hm k.rev) budget' revAdj hj' hi' ⟨q.rev,Fin.rev_lt_rev.mpr jq,qtop⟩

end SkylineCut
