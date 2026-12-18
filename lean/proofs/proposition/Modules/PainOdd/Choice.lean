import Mathlib

namespace PainOdd

def F (q : ℕ) (s c x : ℤ) : ℤ := x^q + s^q - c*(x+s)

private def secant (q : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i)

private lemma secant_mul (q : ℕ) (a b : ℤ) :
    secant q a b * (a - b) = a^q - b^q :=
  geom_sum₂_mul a b q

private lemma secant_mono (q : ℕ) (s : ℤ) (hs : 0 ≤ s) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a ≤ b) : secant q s a ≤ secant q s b := by
  unfold secant
  gcongr

private lemma low_side {q : ℕ} (ho : Odd q) {s c : ℤ} (hs : 1 ≤ s)
    (hl : secant q s (s - 1) ≤ c) (hu : c ≤ secant q s (s + 1))
    (x : ℤ) (hx : x ≤ 0) : F q s c x ≤ 0 := by
  have h : F q s c x = (s + x) * (secant q s (-x) - c) := by
    have ht := secant_mul q s (-x)
    rw [ho.neg_pow, sub_neg_eq_add] at ht
    unfold F
    linarith only [ht]
  rw [h]
  obtain hlt | heq | hgt := lt_trichotomy (-x) s
  · apply mul_nonpos_of_nonneg_of_nonpos (by omega)
    exact sub_nonpos.mpr ((secant_mono q s (by omega) (by omega) (by omega)).trans hl)
  · rw [show s + x = 0 by omega, zero_mul]
  · apply mul_nonpos_of_nonpos_of_nonneg (by omega)
    exact sub_nonneg.mpr (hu.trans (secant_mono q s (by omega) (by omega) (by omega)))

private lemma cross {q : ℕ} (hq : 3 ≤ q) {s c a b : ℤ} (hzero : F q s c 0 ≤ 0) (ha : 0 < a)
    (hb : a < b) (hfa : 0 ≤ F q s c a) : 0 < F q s c b := by
  have hqa : a^q = a * a^(q-1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ q by omega)] using pow_succ' a (q-1)
  have hqb : b^q = b * b^(q-1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ q by omega)] using pow_succ' b (q-1)
  have ha' : 0 ≤ a * (a^(q-1) - c) := by
    unfold F at hzero hfa
    rw [zero_pow (by omega : q ≠ 0)] at hzero
    linarith only [hzero, hfa, hqa]
  have hca := nonneg_of_mul_nonneg_right ha' ha
  have hpow : a^(q-1) < b^(q-1) := pow_lt_pow_left₀ hb ha.le (by omega)
  have hh : a * (a^(q-1) - c) < b * (b^(q-1) - c) := by
    calc
      _ < a * (b^(q-1) - c) := mul_lt_mul_of_pos_left (by omega) ha
      _ ≤ _ := mul_le_mul_of_nonneg_right hb.le (by omega)
  unfold F at hfa ⊢
  linarith only [hfa, hh, hqa, hqb]

private lemma thresholds {q : ℕ} (hq : 3 ≤ q) (ho : Odd q) {s c v : ℤ} (hs : 1 ≤ s)
    (hl : secant q s (s - 1) ≤ c) (hu : c ≤ secant q s (s + 1))
    (hv : F q s c v ≤ 0) (hw : 0 ≤ F q s c (v + 2)) (hw' : 0 < v + 2) :
    (∀ x : ℤ, x ≤ v → F q s c x ≤ 0) ∧ (∀ x : ℤ, v + 2 ≤ x → 0 ≤ F q s c x) := by
  have hz := low_side ho hs hl hu 0 le_rfl
  constructor
  · intro x hx
    by_cases hx0 : x ≤ 0
    · exact low_side ho hs hl hu x hx0
    obtain he | he := hx.eq_or_lt
    · exact he.symm ▸ hv
    by_contra! hn
    exact (cross hq hz (by omega) he hn.le).not_ge hv
  · intro x hx
    obtain he | he := hx.eq_or_lt
    · exact he ▸ hw
    exact (cross hq hz hw' he hw).le

private lemma pick_slope {q : ℕ} (hq : 3 ≤ q) (ho : Odd q) (s v : ℤ) (hs : 1 ≤ s) (hw : 0 < v + 2)
    (hleft : 0 ≤ F q s (secant q s (s-1)) (v+2))
    (hright : F q s (secant q s (s+1)) v ≤ 0) :
    ∃ c : ℤ, (∀ x : ℤ, x ≤ v → F q s c x ≤ 0) ∧
      (∀ x : ℤ, v+2 ≤ x → 0 ≤ F q s c x) := by
  have hh : secant q s (s-1) ≤ secant q s (s+1) :=
    secant_mono q s (by omega) (by omega) (by omega)
  by_cases h : F q s (secant q s (s-1)) v ≤ 0
  · exact ⟨_, thresholds hq ho hs le_rfl hh h hleft hw⟩
  have hv : 0 < v := by
    by_contra! hv
    exact h (low_side ho hs le_rfl hh v hv)
  let c := secant q v (-s)
  have heq : F q s c v = 0 := by
    have he := secant_mul q v (-s)
    rw [ho.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at he
    exact sub_eq_zero.mpr he.symm
  have hp : 0 < v + s := by omega
  have hl : secant q s (s-1) ≤ c := by
    apply le_of_mul_le_mul_right _ hp
    unfold F at h heq
    linarith
  have hu : c ≤ secant q s (s+1) := by
    apply le_of_mul_le_mul_right _ hp
    unfold F at hright heq
    linarith
  have hwc : 0 ≤ F q s c (v+2) :=
    (cross hq (low_side ho hs hl hu 0 le_rfl) hv (by omega) heq.ge).le
  exact ⟨c, thresholds hq ho hs hl hu heq.le hwc hw⟩

theorem choose (n q : ℕ) (hn : 2 ≤ n) (hq : 3 ≤ q) (ho : Odd q) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ n / 2 ∧ ∃ c : ℤ,
      (∀ x : ℤ, x ≤ (n : ℤ) - 1 - 2 * (s : ℤ) → F q s c x ≤ 0) ∧
      (∀ x : ℤ, (n : ℤ) + 1 - 2 * (s : ℤ) ≤ x → 0 ≤ F q s c x) := by
  classical
  let P (i : ℕ) := 1 ≤ i ∧ F q i (secant q i (i+1)) ((n : ℤ) - 1 - 2 * i) ≤ 0
  have hend : P (n/2) := by
    have hs : 1 ≤ ((n/2 : ℕ) : ℤ) := by omega
    exact ⟨by omega, low_side ho hs (secant_mono q _ (by omega) (by omega) (by omega))
      le_rfl _ (by omega)⟩
  have hex : ∃ i, P i := ⟨_, hend⟩
  let s := Nat.find hex
  obtain ⟨hs, hr⟩ : P s := Nat.find_spec hex
  have hs' : s ≤ n/2 := Nat.find_min' hex hend
  refine ⟨s, hs, hs', ?_⟩
  rw [show (n : ℤ) + 1 - 2 * s = ((n : ℤ) - 1 - 2 * s) + 2 by omega]
  apply pick_slope hq ho _ _ (by omega) (by omega) _ hr
  by_cases h1 : s = 1
  · rw [h1]
    have he := secant_mul q 1 0
    rw [one_pow, zero_pow (by omega : q ≠ 0), sub_zero, mul_one] at he
    have hpow : ((n : ℤ) - 1) ≤ ((n : ℤ) - 1)^q :=
      le_self_pow₀ (by omega) (by omega)
    rw [Nat.cast_one, sub_self, he]
    unfold F
    rw [show (n : ℤ) - 1 - 2 * 1 + 2 = (n : ℤ) - 1 by ring, one_pow]
    linarith only [hpow]
  have hmin : ¬ P (s-1) := Nat.find_min hex (show s - 1 < s by omega)
  have hh : 0 < F q ((s-1 : ℕ) : ℤ) (secant q ((s-1 : ℕ) : ℤ) (((s-1 : ℕ) : ℤ)+1))
      ((n : ℤ) - 1 - 2 * ((s-1 : ℕ) : ℤ)) :=
    lt_of_not_ge (fun h => hmin ⟨by omega, h⟩)
  rw [Int.ofNat_sub hs] at hh
  norm_num only [Nat.cast_one] at hh
  rw [sub_add_cancel, show (n : ℤ) - 1 - 2 * ((s : ℤ)-1) =
    (n : ℤ) - 1 - 2 * (s : ℤ) + 2 by ring] at hh
  have hprev := secant_mul q ((s : ℤ)-1) s
  have hnow := secant_mul q (s : ℤ) ((s : ℤ)-1)
  have heq : secant q ((s : ℤ)-1) s = secant q (s : ℤ) ((s : ℤ)-1) := by
    linarith only [hprev, hnow]
  rw [heq] at hh
  unfold F at hh ⊢
  linarith only [hh, hnow]



theorem odd_midpoint (q : ℕ) (ho : Odd q) (m d : ℤ) (hm : 0 ≤ m) :
    2 * m^q ≤ (m+d)^q + (m-d)^q := by
  obtain ⟨k, rfl⟩ := ho
  induction k with
  | zero => simp; omega
  | succ k ih =>
    have hk : Odd (2*k+1) := ⟨k, rfl⟩
    have hsign : 0 ≤ d * ((m+d)^(2*k+1) - (m-d)^(2*k+1)) := by
      rcases le_total 0 d with hd | hd
      · exact mul_nonneg hd (sub_nonneg.mpr (hk.pow_le_pow.mpr (by omega)))
      · exact mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.mpr (hk.pow_le_pow.mpr (by omega)))
    rw [show 2*k.succ+1 = (2*k+1)+2 by omega]
    simp only [pow_add _ (2*k+1) 2]
    calc
      _ ≤ (m^2+d^2) * (2*m^(2*k+1)) := by
        have h := mul_nonneg (sq_nonneg d) (show 0 ≤ 2*m^(2*k+1) by positivity)
        linarith
      _ ≤ (m^2+d^2) * ((m+d)^(2*k+1)+(m-d)^(2*k+1)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by
        have h := mul_nonneg (show 0 ≤ 2*m by omega) hsign
        linarith

end PainOdd
