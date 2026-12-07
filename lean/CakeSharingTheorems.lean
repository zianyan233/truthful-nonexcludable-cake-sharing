import Mathlib

/-!
# Strict incentives and egalitarian welfare in cake sharing

The report domain is the one used in MO-386375. Length is Lebesgue measure
restricted to the unit interval.
-/

open Set MeasureTheory
open scoped symmDiff

namespace CakeSharing

/-- A nonempty finite union of nondegenerate closed subintervals of the unit interval. -/
def IsU (S : Set ℝ) : Prop :=
  ∃ s : Finset (ℝ × ℝ), s.Nonempty ∧ (∀ p ∈ s, p.1 < p.2) ∧
    (∀ p ∈ s, 0 ≤ p.1 ∧ p.2 ≤ 1) ∧ S = ⋃ p ∈ s, Set.Icc p.1 p.2

private abbrev unitSet := Icc (0 : ℝ) 1
private noncomputable abbrev μ : Measure ℝ := volume.restrict unitSet

/-- The Lebesgue length of the part of a set inside the cake. -/
noncomputable def len (S : Set ℝ) : ℝ := μ.real S

private instance : IsFiniteMeasure μ := ⟨by simp [Real.volume_Icc]⟩

theorem IsU.of_Icc {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsU (Icc a b) := by
  refine ⟨{(a, b)}, by simp, ?_, ?_, by simp⟩
  · simpa using hab
  · simpa using And.intro ha hb

theorem IsU.subset_unit {S : Set ℝ} (hS : IsU S) : S ⊆ Icc (0 : ℝ) 1 := by
  obtain ⟨s, _, _, hbounds, rfl⟩ := hS
  refine iUnion_subset fun p => iUnion_subset fun hp => ?_
  exact Icc_subset_Icc (hbounds p hp).1 (hbounds p hp).2

theorem IsU.measurableSet {S : Set ℝ} (hS : IsU S) : MeasurableSet S := by
  obtain ⟨s, _, _, _, rfl⟩ := hS
  exact MeasurableSet.biUnion s.finite_toSet.countable fun p _ => measurableSet_Icc

theorem IsU.union {S T : Set ℝ} (hS : IsU S) (hT : IsU T) : IsU (S ∪ T) := by
  classical
  obtain ⟨s, hs, hslt, hsbounds, rfl⟩ := hS
  obtain ⟨t, _, htlt, htbounds, rfl⟩ := hT
  refine ⟨s ∪ t, hs.mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (hslt p) (htlt p)
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (hsbounds p) (htbounds p)
  · exact (Finset.set_biUnion_union _ _ _).symm

private theorem len_mono {S T : Set ℝ} (h : S ⊆ T) : len S ≤ len T :=
  measureReal_mono h

private theorem len_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    len (Icc a b) = b - a := by
  rw [len, measureReal_restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab)]

/-- T3. Both strict incentive conditions fail at a fixed opponent report.
Only the outcome at the full-cake report needs to be admissible. -/
theorem strict_dsic_impossible (e : ℝ) (_he₀ : 0 < e) (he₁ : e < 1) (B : Set ℝ)
    (f : Set ℝ → Set ℝ → Set ℝ)
    (hvalid : IsU (f (Icc (0 : ℝ) 1) B)) (hbudget : len (f (Icc (0 : ℝ) 1) B) ≤ e) :
    (¬ ∀ A X, IsU A → IsU X → 0 < len (symmDiff X A) →
      len (f X B ∩ A) < len (f A B ∩ A)) ∧
    (¬ ∀ A X, IsU A → IsU X → X ≠ A →
      len (f X B ∩ A) < len (f A B ∩ A)) := by
  let A := f unitSet B
  have hunit : IsU unitSet := IsU.of_Icc zero_lt_one le_rfl le_rfl
  have hlen : len unitSet = 1 := by rw [len_Icc le_rfl le_rfl zero_le_one, sub_zero]
  have hdiff : 0 < len (symmDiff unitSet A) := by
    rw [symmDiff_comm, symmDiff_of_le hvalid.subset_unit]
    have hsplit : len (unitSet \ A) + len (unitSet ∩ A) = len unitSet :=
      measureReal_sdiff_add_inter hvalid.measurableSet
    rw [inter_eq_right.mpr hvalid.subset_unit, hlen] at hsplit
    change len A ≤ e at hbudget
    linarith
  have hne : unitSet ≠ A := by
    intro heq
    rw [heq, symmDiff_self] at hdiff
    simp [len] at hdiff
  have hpayoff : len (f A B ∩ A) ≤ len (f unitSet B ∩ A) := by
    change len (f A B ∩ A) ≤ len (A ∩ A)
    simpa using (len_mono (S := f A B ∩ A) (T := A) inter_subset_right)
  exact ⟨fun h => (not_lt_of_ge hpayoff) (h A unitSet hvalid hunit hdiff),
    fun h => (not_lt_of_ge hpayoff) (h A unitSet hvalid hunit hne)⟩

/-- The egalitarian benchmark, expressed using the shared and exclusive lengths. -/
noncomputable def optEgal (e : ℝ) (A B : Set ℝ) : ℝ :=
  let shared := min e (len (A ∩ B))
  shared + min ((e - shared) / 2) (min (len (A \ B)) (len (B \ A)))

private theorem optEgal_with_half {e : ℝ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hlenA : 1 / 2 ≤ len A)
    (hlenB : len B = 1 / 2) (hcap : len (A ∩ B) ≤ e) :
    optEgal e A B = min (1 / 2) ((e + len (A ∩ B)) / 2) := by
  have hsplitA : len (A \ B) + len (A ∩ B) = len A :=
    measureReal_sdiff_add_inter hB
  have hsplitB : len (B \ A) + len (A ∩ B) = len B := by
    rw [inter_comm A B]
    exact measureReal_sdiff_add_inter hA
  have hdiff : len (B \ A) ≤ len (A \ B) := by linarith
  rw [optEgal, min_eq_right hcap, min_eq_right hdiff, add_min, min_comm]
  congr 1 <;> linarith

private theorem len_union_of_null_inter {S T : Set ℝ} (hT : MeasurableSet T)
    (hnull : len (S ∩ T) = 0) : len (S ∪ T) = len S + len T := by
  have h : len (S ∪ T) + len (S ∩ T) = len S + len T := measureReal_union_add_inter hT
  simpa [hnull] using h

private theorem approximation_bound {e α : ℝ} (he : 0 < e) (hα : 0 ≤ α)
    (h : α * min (1 / 2) (e * (1 + α / 2) / 2) ≤ e - α * e / 2) :
    α ≤ max (2 * (Real.sqrt 2 - 1)) (2 * e / (1 + e)) := by
  rcases le_total (1 / 2) (e * (1 + α / 2) / 2) with hmin | hmin
  · rw [min_eq_left hmin] at h
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (by linarith : 0 < 1 + e)).mpr
    linarith
  · rw [min_eq_right hmin] at h
    have hprod : 0 ≤ e * (4 - (α ^ 2 + 4 * α)) := by nlinarith only [h]
    have hpoly : 0 ≤ 4 - (α ^ 2 + 4 * α) := (mul_nonneg_iff_of_pos_left he).mp hprod
    apply le_trans _ (le_max_left _ _)
    have hsquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    by_contra! hgt
    have hpos : 0 < α + 2 + 2 * Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
    have hstrict := mul_pos (show 0 < α + 2 - 2 * Real.sqrt 2 by linarith) hpos
    nlinarith only [hstrict, hsquare, hpoly]

/-- T4c. A budget-feasible rule with admissible outputs and weak DSIC for its
first agent cannot guarantee an egalitarian factor above the stated bound. -/
theorem egalitarian_universal_upper_bound (e : ℝ) (he₀ : 0 < e) (he₁ : e < 1)
    (f : Set ℝ → Set ℝ → Set ℝ)
    (hbudget : ∀ A B, IsU A → IsU B → len (f A B) ≤ e)
    (hdsic : ∀ A X B, IsU A → IsU X → IsU B →
      len (f X B ∩ A) ≤ len (f A B ∩ A))
    (hvalid : ∀ A B, IsU A → IsU B → IsU (f A B))
    (α : ℝ) (hα : 0 ≤ α)
    (happrox : ∀ A B, IsU A → IsU B →
      α * optEgal e A B ≤ min (len (f A B ∩ A)) (len (f A B ∩ B))) :
    α ≤ max (2 * (Real.sqrt 2 - 1)) (2 * e / (1 + e)) := by
  let L := Icc (0 : ℝ) (1 / 2)
  let R := Icc (1 / 2 : ℝ) 1
  have hL : IsU L := IsU.of_Icc (by norm_num) le_rfl (by norm_num)
  have hR : IsU R := IsU.of_Icc (by norm_num) (by norm_num) le_rfl
  have hlenL : len L = 1 / 2 := by
    rw [len_Icc le_rfl (by norm_num) (by norm_num), sub_zero]
  have hlenR : len R = 1 / 2 := by
    rw [len_Icc (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hunion : L ∪ R = unitSet :=
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have hnull : len (L ∩ R) = 0 := by
    have hinter : L ∩ R = {(1 / 2 : ℝ)} := by
      ext t
      simp only [L, R, mem_inter_iff, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, hle⟩, ⟨hge, _⟩⟩
        exact le_antisymm hle hge
      · rintro rfl
        norm_num
    simp [hinter, len, measureReal_def]
  have hopt : optEgal e L R = e / 2 := by
    rw [optEgal_with_half hL.measurableSet hR.measurableSet hlenL.ge hlenR
      (by rw [hnull]; exact he₀.le), hnull, add_zero, min_eq_right (by linarith)]
  let Y := f L R
  let P := L ∪ Y
  let Z := f P R
  have hY : IsU Y := hvalid L R hL hR
  have hP : IsU P := hL.union hY
  have hYlen : len Y = len (Y ∩ L) + len (Y ∩ R) := by
    have hunionY : (Y ∩ L) ∪ (Y ∩ R) = Y := by
      rw [← inter_union_distrib_left, hunion, inter_eq_left.mpr hY.subset_unit]
    have hsubset : (Y ∩ L) ∩ (Y ∩ R) ⊆ L ∩ R := fun _ ht => ⟨ht.1.2, ht.2.2⟩
    have hnullY : len ((Y ∩ L) ∩ (Y ∩ R)) = 0 :=
      measureReal_mono_null hsubset hnull
    simpa only [hunionY] using
      (len_union_of_null_inter (hY.measurableSet.inter hR.measurableSet) hnullY)
  have hcommon : len (P ∩ R) = len (Y ∩ R) := by
    have hnullP : len ((L ∩ R) ∩ (Y ∩ R)) = 0 :=
      measureReal_mono_null (μ := μ) inter_subset_left hnull
    rw [show P ∩ R = (L ∩ R) ∪ (Y ∩ R) from union_inter_distrib_right ..,
      len_union_of_null_inter (hY.measurableSet.inter hR.measurableSet) hnullP, hnull, zero_add]
  have hfirst := happrox L R hL hR
  rw [hopt, le_min_iff] at hfirst
  have hx : α * (e / 2) ≤ len (Y ∩ L) := hfirst.1
  have hy : α * (e / 2) ≤ len (Y ∩ R) := hfirst.2
  have hoptP : optEgal e P R = min (1 / 2) ((e + len (Y ∩ R)) / 2) := by
    have hcap : len (P ∩ R) ≤ e := by
      rw [hcommon]
      exact (len_mono inter_subset_left).trans (hbudget L R hL hR)
    rw [optEgal_with_half hP.measurableSet hR.measurableSet
      (hlenL.ge.trans (len_mono (show L ⊆ P from subset_union_left))) hlenR hcap, hcommon]
  -- At the enlarged profile, the first agent can secure all of Y by reporting L.
  have hsecure : len Y ≤ len (Z ∩ P) := by
    have h := hdsic P L R hP hL hR
    change len (Y ∩ P) ≤ len (Z ∩ P) at h
    rwa [inter_eq_left.mpr (show Y ⊆ P from subset_union_right)] at h
  have hsplitZ : len (Z ∩ P) + len (Z \ P) = len Z :=
    measureReal_inter_add_sdiff hP.measurableSet
  have hsplitR : len ((Z ∩ R) ∩ P) + len ((Z ∩ R) \ P) = len (Z ∩ R) :=
    measureReal_inter_add_sdiff hP.measurableSet
  have hinside : len ((Z ∩ R) ∩ P) ≤ len (Y ∩ R) := by
    rw [← hcommon]
    exact len_mono fun _ ht => ⟨ht.2, ht.1.2⟩
  have houtside : len ((Z ∩ R) \ P) ≤ len (Z \ P) :=
    len_mono fun _ ht => ⟨ht.1.1, ht.2⟩
  have hpayoff : len (Z ∩ R) ≤ e - len (Y ∩ L) := by
    have hcap : len Z ≤ e := hbudget P R hP hR
    linarith
  have hsecond : α * optEgal e P R ≤ len (Z ∩ R) :=
    (happrox P R hP hR).trans (min_le_right _ _)
  have hbench : min (1 / 2) (e * (1 + α / 2) / 2) ≤ optEgal e P R := by
    rw [hoptP]
    exact min_le_min le_rfl (by linarith only [hy])
  apply approximation_bound he₀ hα
  calc
    α * min (1 / 2) (e * (1 + α / 2) / 2) ≤ α * optEgal e P R :=
      mul_le_mul_of_nonneg_left hbench hα
    _ ≤ len (Z ∩ R) := hsecond
    _ ≤ e - α * e / 2 := by linarith only [hpayoff, hx]

#print axioms IsU
#print axioms len
#print axioms IsU.of_Icc
#print axioms IsU.subset_unit
#print axioms IsU.measurableSet
#print axioms IsU.union
#print axioms strict_dsic_impossible
#print axioms optEgal
#print axioms egalitarian_universal_upper_bound

end CakeSharing
