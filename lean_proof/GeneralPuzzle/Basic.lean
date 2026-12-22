/-!
# GeneralPuzzle.Basic

Foundational definitions and lemmas for finite puzzle actions under left-to-right
word composition:
- `run`, `run_append`, `invWord`, `run_invWord`;
- `blockProd`, pairwise-commuting block decomposition over partitions, and
  finite-order cyclic compensation `compExp T e` for arbitrary move order `e ≥ 1`
  and any divisor `m ∣ e`;
- exact ball word count `ballWords g L ≤ 2 * g ^ L` and the finite pigeonhole
  counting lower bound.
-/

namespace GeneralPuzzle

/-! ## Left-to-right word execution and inverses -/

/-- Execute a word `w : List G` left-to-right on state `s : α`. -/
def run {α G : Type} (act : α → G → α) (s : α) (w : List G) : α :=
  w.foldl act s

@[simp] theorem run_nil {α G : Type} (act : α → G → α) (s : α) :
    run act s [] = s := rfl

@[simp] theorem run_cons {α G : Type} (act : α → G → α) (s : α) (g : G) (w : List G) :
    run act s (g :: w) = run act (act s g) w := rfl

theorem run_append {α G : Type} (act : α → G → α) (s : α) (w₁ w₂ : List G) :
    run act s (w₁ ++ w₂) = run act (run act s w₁) w₂ := by
  induction w₁ generalizing s with
  | nil => rfl
  | cons g gs ih => simp [run_cons, ih]

/-- Repeat a word `w` `k` times (concatenation). -/
def repWord {G : Type} (w : List G) : Nat → List G
  | 0 => []
  | k + 1 => w ++ repWord w k

@[simp] theorem length_repWord {G : Type} (w : List G) (k : Nat) :
    (repWord w k).length = k * w.length := by
  induction k with
  | zero => simp [repWord]
  | succ k ih =>
    simp [repWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem repWord_add {G : Type} (w : List G) (a b : Nat) :
    repWord w (a + b) = repWord w a ++ repWord w b := by
  induction a with
  | zero => simp [repWord]
  | succ a ih =>
    rw [Nat.succ_add, repWord, repWord, ih, List.append_assoc]

theorem run_repWord_id {α G : Type} (act : α → G → α) (w : List G)
    (hid : ∀ s, run act s w = s) (k : Nat) (s : α) :
    run act s (repWord w k) = s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [repWord, run_append, hid, ih]

theorem run_repWord_mul {α G : Type} (act : α → G → α) (w : List G) (e : Nat)
    (he : ∀ s, run act s (repWord w e) = s) (q : Nat) (s : α) :
    run act s (repWord w (q * e)) = s := by
  induction q generalizing s with
  | zero => simp [repWord]
  | succ q ih =>
    rw [Nat.succ_mul, repWord_add, run_append, ih, he]

/-- A generator set has pointwise inverses via `inv : G → G`. -/
def HasInverses {α G : Type} (act : α → G → α) (inv : G → G) : Prop :=
  (∀ s g, act (act s g) (inv g) = s) ∧ (∀ s g, act (act s (inv g)) g = s)

/-- Formal inverse of a word under left-to-right composition. -/
def invWord {G : Type} (inv : G → G) (w : List G) : List G :=
  (w.map inv).reverse

@[simp] theorem length_invWord {G : Type} (inv : G → G) (w : List G) :
    (invWord inv w).length = w.length := by
  simp [invWord]

theorem run_invWord_right {α G : Type} {act : α → G → α} {inv : G → G}
    (hinv : HasInverses act inv) (w : List G) (s : α) :
    run act (run act s w) (invWord inv w) = s := by
  induction w generalizing s with
  | nil => rfl
  | cons g gs ih =>
    have hw : invWord inv (g :: gs) = invWord inv gs ++ [inv g] := by
      simp [invWord]
    rw [run_cons, hw, run_append, ih]
    exact hinv.1 s g

theorem run_invWord_left {α G : Type} {act : α → G → α} {inv : G → G}
    (hinv : HasInverses act inv) (w : List G) (s : α) :
    run act (run act s (invWord inv w)) w = s := by
  induction w generalizing s with
  | nil => rfl
  | cons g gs ih =>
    have hw : invWord inv (g :: gs) = invWord inv gs ++ [inv g] := by
      simp [invWord]
    rw [hw, run_append, run_cons]
    have h1 : run act (run act s (invWord inv gs)) [inv g] =
        act (run act s (invWord inv gs)) (inv g) := rfl
    rw [h1, hinv.2]
    exact ih s

theorem run_word_injective {α G : Type} {act : α → G → α} {inv : G → G}
    (hinv : HasInverses act inv) (w : List G) :
    Function.Injective (fun s => run act s w) := by
  intro s₁ s₂ h
  have h1 := congrArg (fun x => run act x (invWord inv w)) h
  simpa [run_invWord_right hinv] using h1

/-! ## Pairwise commuting moves and finite-order cyclic compensation -/

/-- Two words commute on `act`. -/
def WordsCommute {α G : Type} (act : α → G → α) (w₁ w₂ : List G) : Prop :=
  ∀ s, run act (run act s w₁) w₂ = run act (run act s w₂) w₁

/-- A list of generators pairwise commutes on `act`. -/
def PairwiseCommute {α G : Type} (act : α → G → α) (gs : List G) : Prop :=
  ∀ g₁ ∈ gs, ∀ g₂ ∈ gs, ∀ s, act (act s g₁) g₂ = act (act s g₂) g₁

theorem run_comm_single {α G : Type} (act : α → G → α) (g : G) (w : List G)
    (hcomm : ∀ g' ∈ w, ∀ s, act (act s g) g' = act (act s g') g) :
    ∀ s, run act (act s g) w = act (run act s w) g := by
  induction w with
  | nil => intro s; rfl
  | cons g' gs ih =>
    intro s
    rw [run_cons, run_cons]
    rw [hcomm g' (by simp) s]
    exact ih (fun x hx => hcomm x (by simp [hx])) (act s g')

theorem run_append_comm {α G : Type} (act : α → G → α) (w₁ w₂ : List G)
    (hcomm : ∀ g₁ ∈ w₁, ∀ g₂ ∈ w₂, ∀ s, act (act s g₁) g₂ = act (act s g₂) g₁) :
    WordsCommute act w₁ w₂ := by
  induction w₁ with
  | nil => intro s; rfl
  | cons g₁ gs₁ ih =>
    intro s
    rw [run_cons, ih (fun x hx => hcomm x (by simp [hx])),
        run_comm_single act g₁ w₂ (fun g₂ hg₂ => hcomm g₁ (by simp) g₂ hg₂),
        run_cons]

theorem mem_repWord_imp {G : Type} {w : List G} {k : Nat} {x : G}
    (hx : x ∈ repWord w k) : x ∈ w := by
  induction k with
  | zero => simp [repWord] at hx
  | succ k ih =>
    simp only [repWord, List.mem_append] at hx
    rcases hx with h | h
    · exact h
    · exact ih h

/-- If every generator in `w` has order dividing `e` and `w` pairwise commutes,
    then repeating `w` `e` times acts as the identity. -/
theorem run_repWord_comm_order {α G : Type} (act : α → G → α) (e : Nat) (w : List G)
    (hcomm : PairwiseCommute act w)
    (hord : ∀ g ∈ w, ∀ s, run act s (repWord [g] e) = s) :
    ∀ s, run act s (repWord w e) = s := by
  induction w with
  | nil =>
    intro s
    exact run_repWord_id act [] (fun _ => rfl) e s
  | cons g gs ih =>
    have hgs_comm : PairwiseCommute act gs :=
      fun x hx y hy => hcomm x (by simp [hx]) y (by simp [hy])
    have hgs_ord : ∀ x ∈ gs, ∀ s, run act s (repWord [x] e) = s :=
      fun x hx => hord x (by simp [hx])
    have hstep : ∀ k s, run act s (repWord (g :: gs) k) =
        run act (run act s (repWord [g] k)) (repWord gs k) := by
      intro k
      induction k with
      | zero => intro s; rfl
      | succ k ihk =>
        intro s
        rw [repWord, run_append, run_cons, ihk]
        have hcomm_gs_rep : WordsCommute act gs (repWord [g] k) := by
          apply run_append_comm
          intro x hx y hy
          have hy_eq : y = g := by simpa using mem_repWord_imp hy
          rw [hy_eq]
          exact hcomm x (by simp [hx]) g (by simp)
        rw [repWord, run_append, repWord, run_append]
        have hsingle : run act s [g] = act s g := rfl
        rw [hsingle, hcomm_gs_rep (act s g)]
    intro s
    rw [hstep e s, hord g (by simp) s, ih hgs_comm hgs_ord s]

/-- If `w` is a list of pairwise-commuting generators and `parts` is a list of sub-lists
    such that `parts.flatten` is a permutation of `w` (or more simply, every generator in
    `w` occurs once in `parts.flatten` and vice versa — here phrased via `List.Perm`),
    then executing `parts.flatten` equals executing `w`. -/
theorem run_perm_of_pairwiseCommute {α G : Type} (act : α → G → α) {w₁ w₂ : List G}
    (hp : w₁.Perm w₂) (hcomm : PairwiseCommute act w₂) :
    ∀ s, run act s w₁ = run act s w₂ := by
  induction hp with
  | nil => intro s; rfl
  | cons x _ ih =>
    intro s
    rw [run_cons, run_cons]
    exact ih (fun a ha b hb => hcomm a (by simp [ha]) b (by simp [hb])) (act s x)
  | swap x y l =>
    intro s
    simp only [run_cons]
    rw [hcomm y (by simp) x (by simp)]
  | trans hp₁ hp₂ ih₁ ih₂ =>
    intro s
    have hcomm₁ : PairwiseCommute act _ := fun a ha b hb =>
      hcomm a (hp₂.subset ha) b (hp₂.subset hb)
    rw [ih₁ hcomm₁ s, ih₂ hcomm s]

/-- Minimal compensating exponent `(-T mod e)` in `{0, ..., e - 1}`. -/
def compExp (T e : Nat) : Nat :=
  (e - T % e) % e

theorem compExp_lt {T e : Nat} (he : 0 < e) : compExp T e < e :=
  Nat.mod_lt _ he

theorem add_compExp_mod_eq_zero (T e : Nat) (he : 0 < e) :
    (T + compExp T e) % e = 0 := by
  unfold compExp
  have hlt : T % e < e := Nat.mod_lt T he
  by_cases h0 : T % e = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    exact h0
  · have hpos : 0 < T % e := Nat.pos_of_ne_zero h0
    have hsub : e - T % e < e := Nat.sub_lt he hpos
    rw [Nat.mod_eq_of_lt hsub]
    have h1 : (T + (e - T % e)) % e = (T % e + (e - T % e)) % e := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hsub]
    rw [h1, Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.mod_self]

/-- **General cyclic-grading balance:** if `m ∣ e`, then `T + compExp T e ≡ 0 (mod m)`. -/
theorem add_compExp_mod_dvd {T e m : Nat} (he : 0 < e) (hdvd : m ∣ e) :
    (T + compExp T e) % m = 0 := by
  have he0 : e ∣ (T + compExp T e) := Nat.dvd_of_mod_eq_zero (add_compExp_mod_eq_zero T e he)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd he0)

/-! ## Ball word counting and finite pigeonhole lower bound -/

/-- Exact number of words of length `≤ L` over an alphabet of size `g`. -/
def ballWords (g : Nat) : Nat → Nat
  | 0 => 1
  | L + 1 => ballWords g L + g ^ (L + 1)

theorem ballWords_le_two_mul_pow (g L : Nat) (hg : 2 ≤ g) :
    ballWords g L ≤ 2 * g ^ L := by
  induction L with
  | zero => simp [ballWords]
  | succ L ih =>
    have h1 : ballWords g L ≤ 2 * g ^ L := ih
    have h2 : 2 * g ^ L ≤ g * g ^ L := Nat.mul_le_mul_right (g ^ L) hg
    have h3 : g ^ (L + 1) = g * g ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [ballWords, h3]
    omega

/-- All words of exact length `k` over `Fin g`. -/
def wordsOfLen (g : Nat) : Nat → List (List (Fin g))
  | 0 => [[]]
  | k + 1 => (List.finRange g).flatMap (fun c => (wordsOfLen g k).map (c :: ·))

theorem length_wordsOfLen (g k : Nat) : (wordsOfLen g k).length = g ^ k := by
  induction k with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    simp only [wordsOfLen, List.length_flatMap, List.length_map, ih]
    have hsum : (List.map (fun _ : Fin g => g ^ k) (List.finRange g)).sum = g * g ^ k := by
      have h1 : ∀ (l : List (Fin g)), (l.map (fun _ => g ^ k)).sum = l.length * g ^ k := by
        intro l
        induction l with
        | nil => simp
        | cons _ tl iht => simp [iht, Nat.succ_mul, Nat.add_comm]
      rw [h1, List.length_finRange]
    rw [hsum, Nat.pow_succ, Nat.mul_comm]

theorem mem_wordsOfLen {g k : Nat} (w : List (Fin g)) (hw : w.length = k) :
    w ∈ wordsOfLen g k := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons _ _ => simp at hw
  | succ k ih =>
    cases w with
    | nil => simp at hw
    | cons c cs =>
      simp only [wordsOfLen, List.mem_flatMap, List.mem_map]
      refine ⟨c, List.mem_finRange c, cs, ih cs (by simpa using hw), rfl⟩

/-- All words of length `≤ L` over `Fin g`. -/
def wordsUpTo (g : Nat) : Nat → List (List (Fin g))
  | 0 => wordsOfLen g 0
  | L + 1 => wordsUpTo g L ++ wordsOfLen g (L + 1)

theorem length_wordsUpTo (g L : Nat) : (wordsUpTo g L).length = ballWords g L := by
  induction L with
  | zero => simp [wordsUpTo, wordsOfLen, ballWords]
  | succ L ih =>
    simp [wordsUpTo, ballWords, List.length_append, ih, length_wordsOfLen]

theorem mem_wordsUpTo {g L : Nat} (w : List (Fin g)) (hw : w.length ≤ L) :
    w ∈ wordsUpTo g L := by
  induction L with
  | zero =>
    have h0 : w.length = 0 := Nat.le_zero.mp hw
    exact mem_wordsOfLen w h0
  | succ L ih =>
    simp only [wordsUpTo, List.mem_append]
    rcases Nat.eq_or_lt_of_le hw with heq | hlt
    · exact Or.inr (mem_wordsOfLen w heq)
    · exact Or.inl (ih (Nat.lt_succ_iff.mp hlt))

/-- If every element of a duplicate-free state list `S` is reachable from `s₀` within
    `L` moves (for `2 ≤ g`), then `|S| ≤ 2 * g ^ L`. -/
theorem finite_counting_lower_bound {α : Type} {g : Nat} (hg : 2 ≤ g)
    (act : α → Fin g → α) (s₀ : α) (S : List α) (hS : S.Nodup) (L : Nat)
    (hreach : ∀ x ∈ S, ∃ w : List (Fin g), w.length ≤ L ∧ run act s₀ w = x) :
    S.length ≤ 2 * g ^ L := by
  have hsub : ∀ x ∈ S, x ∈ (wordsUpTo g L).map (run act s₀) := by
    intro x hx
    rcases hreach x hx with ⟨w, hlen, rfl⟩
    exact List.mem_map.mpr ⟨w, mem_wordsUpTo w hlen, rfl⟩
  have hle : S.length ≤ ((wordsUpTo g L).map (run act s₀)).length := by
    generalize (wordsUpTo g L).map (run act s₀) = T at hsub ⊢
    clear hreach hg act s₀
    induction S generalizing T with
    | nil => exact Nat.zero_le _
    | cons a as ih =>
      rcases List.nodup_cons.mp hS with ⟨ha_not, has⟩
      have haT : a ∈ T := hsub a (by simp)
      rcases List.append_of_mem haT with ⟨l₁, l₂, rfl⟩
      have hsub' : ∀ x ∈ as, x ∈ l₁ ++ l₂ := by
        intro x hx
        have hxT := hsub x (by simp [hx])
        simp only [List.mem_append, List.mem_cons] at hxT ⊢
        rcases hxT with h1 | rfl | h2
        · exact Or.inl h1
        · exact absurd hx ha_not
        · exact Or.inr h2
      have ih_res := ih has (l₁ ++ l₂) hsub'
      simp only [List.length_cons, List.length_append] at ih_res ⊢
      omega
  rw [List.length_map, length_wordsUpTo] at hle
  exact Nat.le_trans hle (ballWords_le_two_mul_pow g L hg)

end GeneralPuzzle
