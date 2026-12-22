import GeneralPuzzle.Basic

/-!
# GeneralPuzzle.TubeStage

Abstract formalization of the **Tube-Stage Action and Exact Compensation Lemma**
and the **Automatic Fiber Independence Lower Bound** for an arbitrary
component-decomposed puzzle satisfying Axioms (P1)–(P2):

- A puzzle state consists of components indexed by `o : Comp`, each with state
  type `State o` and a generator action `act o : State o → Gen → State o` with
  pointwise inverses `inv : Gen → Gen`.
- A **batched box** `I × J` embeds into `Comp` via an injective map
  `fiber : Col → Row → Comp` (with every fiber sharing one state type `S` via
  `State (fiber x y) = S`).
- **Parallel column moves** `colMove : Col → Gen` pairwise commute on every
  component, have order dividing `e` on every component, act as `aStar` on
  `fiber x y`, and fix `fiber x' y` for `x' ≠ x`.
- **Local conjugators** `conjWord : Row → Target → List Gen` have length `≤ L0`,
  realize `targetAct γ` on `fiber x y` via `B a_x B⁻¹` uniformly in `x ∈ I`, and
  satisfy the one-line **Disjoint-Support Isolation** axiom:
  for every `x ∈ I`, `y ∈ J`, `γ`, and every component `o ≠ fiber x y`, either
  `colMove x` fixes `o` or `conjWord y γ` fixes `o`.

From this single axiom we prove:
1. `tubeStage_length_le`: exact word-length bound `|W_T| ≤ |I| + 2 * |V| * |Y| * L0`;
2. `tubeStage_on_target`: on every `(x, y) ∈ I × Y`, `W_T` acts as `targetAct (assign x y)`;
3. `tubeStage_outside`: on every component `o` outside `{fiber x y | x ∈ I, y ∈ Y}`,
   `W_T` acts identically to the bare parallel block `I.map colMove`;
4. `box_compensation_outside`: `T` tube stages followed by `compExp T e` repetitions
   of `I.map colMove` act as the exact identity on every component outside `I × J`;
5. `box_reverse_independence`: any box solver reaching `u₀` from every prescribed
   fiber assignment in `X₀^{I × J}` (while fixing outside components) implies, by
   word inversion, that every assignment in `X₀^{I × J}` is reachable from the
   solved state, yielding the automatic independence lower bound `|targets| ≤ |Ω|`.
-/

namespace GeneralPuzzle

/-- Build the combined conjugator word `B(v) := ∏_{y ∈ Y} conjWord y (choice v y)`. -/
def blockConj {Row Target Gen : Type}
    (conjWord : Row → Target → List Gen) (Y : List Row) (choice : Row → Target) : List Gen :=
  (Y.map (fun y => conjWord y (choice y))).flatten

theorem length_blockConj_le {Row Target Gen : Type}
    (conjWord : Row → Target → List Gen) (L0 : Nat)
    (hlen : ∀ y γ, (conjWord y γ).length ≤ L0)
    (Y : List Row) (choice : Row → Target) :
    (blockConj conjWord Y choice).length ≤ Y.length * L0 := by
  unfold blockConj
  induction Y with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h1 := hlen y (choice y)
    have h2 : (ys.length + 1) * L0 = L0 + ys.length * L0 := by
      rw [Nat.succ_mul, Nat.add_comm]
    omega

/-- Build the tube-stage word `W_T := ∏_{v ∈ V} (B(v) · A(X_v) · B(v)⁻¹)` given
    a list `buckets : List (Val × List Col)` representing the partition of `I`
    into subsets `X_v` indexed by `v ∈ V`. -/
def tubeStageWord {Col Row Val Target Gen : Type}
    (inv : Gen → Gen)
    (colMove : Col → Gen)
    (conjWord : Row → Target → List Gen)
    (Y : List Row)
    (choice : Val → Row → Target)
    (buckets : List (Val × List Col)) : List Gen :=
  (buckets.map fun p =>
    blockConj conjWord Y (choice p.1) ++ p.2.map colMove ++
      invWord inv (blockConj conjWord Y (choice p.1))).flatten

/-- Exact length bound for a tube-stage word. -/
theorem tubeStage_length_le {Col Row Val Target Gen : Type}
    (inv : Gen → Gen)
    (colMove : Col → Gen)
    (conjWord : Row → Target → List Gen)
    (L0 : Nat)
    (hlen : ∀ y γ, (conjWord y γ).length ≤ L0)
    (Y : List Row)
    (choice : Val → Row → Target)
    (buckets : List (Val × List Col)) :
    (tubeStageWord inv colMove conjWord Y choice buckets).length ≤
      (buckets.map (fun p => p.2.length)).sum + 2 * buckets.length * (Y.length * L0) := by
  unfold tubeStageWord
  induction buckets with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_map,
      length_invWord, List.sum_cons, List.length_cons]
    have hB := length_blockConj_le conjWord L0 hlen Y (choice hd.1)
    have hmul : 2 * (tl.length + 1) * (Y.length * L0) =
        2 * (Y.length * L0) + 2 * tl.length * (Y.length * L0) := by
      have : 2 * (tl.length + 1) = 2 + 2 * tl.length := by omega
      rw [this, Nat.add_mul]
    omega

/-- Helper: if every word in `ws` fixes state `s` on `act`, then `ws.flatten` fixes `s`. -/
theorem run_flatten_id {α G : Type} (act : α → G → α) (ws : List (List G))
    (hid : ∀ w ∈ ws, ∀ s, run act s w = s) :
    ∀ s, run act s ws.flatten = s := by
  induction ws with
  | nil => intro s; rfl
  | cons w ws ih =>
    intro s
    rw [List.flatten_cons, run_append, hid w (by simp) s]
    exact ih (fun w' hw' => hid w' (by simp [hw'])) s

/-- Helper: if a word `B` acts as identity on `act`, then `B ++ A ++ B⁻¹` acts identically to `A`. -/
theorem run_conj_id_left {α G : Type} (act : α → G → α) (inv : G → G)
    (hinv : HasInverses act inv) (B A : List G)
    (hB : ∀ s, run act s B = s) (s : α) :
    run act s (B ++ A ++ invWord inv B) = run act s A := by
  have hBinv : ∀ s', run act s' (invWord inv B) = s' := by
    intro s'
    have h1 := run_invWord_right hinv B s'
    rw [hB s'] at h1
    exact h1
  rw [run_append, run_append, hB s, hBinv]

/-- Helper: if a word `A` acts as identity on `act`, then `B ++ A ++ B⁻¹` acts as identity. -/
theorem run_conj_id_mid {α G : Type} (act : α → G → α) (inv : G → G)
    (hinv : HasInverses act inv) (B A : List G)
    (hA : ∀ s, run act s A = s) (s : α) :
    run act s (B ++ A ++ invWord inv B) = s := by
  rw [run_append, run_append, hA, run_invWord_right hinv]

/-- Helper: on a list `Y` with `Y.Nodup` containing `y`, if `conjWord y' γ` fixes `act`
    for all `y' ≠ y`, then `blockConj conjWord Y choice` acts identically to `conjWord y (choice y)`. -/
theorem run_blockConj_single {Row Target α G : Type}
    (act : α → G → α)
    (conjWord : Row → Target → List G)
    (Y : List Row) (hY : Y.Nodup) (y : Row) (hy : y ∈ Y)
    (choice : Row → Target)
    (hother : ∀ y' ∈ Y, y' ≠ y → ∀ s, run act s (conjWord y' (choice y')) = s) :
    ∀ s, run act s (blockConj conjWord Y choice) = run act s (conjWord y (choice y)) := by
  unfold blockConj
  induction Y with
  | nil => simp at hy
  | cons y0 ys ih =>
    rcases List.nodup_cons.mp hY with ⟨hy0_not, hys_nodup⟩
    simp only [List.map_cons, List.flatten_cons]
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy_in_ys
    · intro s
      rw [run_append]
      have hrest : ∀ s', run act s' (ys.map (fun y' => conjWord y' (choice y'))).flatten = s' := by
        apply run_flatten_id
        intro w hw
        rcases List.mem_map.mp hw with ⟨y', hy', rfl⟩
        have hne : y' ≠ y := fun h => hy0_not (h ▸ hy')
        exact hother y' (by simp [hy']) hne
      exact hrest _
    · intro s
      have hne : y0 ≠ y := fun h => hy0_not (h ▸ hy_in_ys)
      rw [run_append, hother y0 (by simp) hne s]
      exact ih hys_nodup hy_in_ys (fun y' hy' hne' => hother y' (by simp [hy']) hne') s

/-- Helper: if `colMove x'` fixes `act` for all `x' ∈ X`, then `X.map colMove` fixes `act`. -/
theorem run_map_id {Col α G : Type} (act : α → G → α) (colMove : Col → G)
    (X : List Col) (hfix : ∀ x' ∈ X, ∀ s, act s (colMove x') = s) :
    ∀ s, run act s (X.map colMove) = s := by
  induction X with
  | nil => intro s; rfl
  | cons x0 xs ih =>
    intro s
    rw [List.map_cons, run_cons, hfix x0 (by simp) s]
    exact ih (fun x' hx' => hfix x' (by simp [hx'])) s

/-- Helper: on a list `Xv` with `Xv.Nodup` containing `x`, if `colMove x'` fixes `act`
    for all `x' ≠ x`, then `Xv.map colMove` acts identically to `[colMove x]`. -/
theorem run_map_single {Col α G : Type} (act : α → G → α) (colMove : Col → G)
    (X : List Col) (hX : X.Nodup) (x : Col) (hx : x ∈ X)
    (hother : ∀ x' ∈ X, x' ≠ x → ∀ s, act s (colMove x') = s) :
    ∀ s, run act s (X.map colMove) = act s (colMove x) := by
  induction X with
  | nil => simp at hx
  | cons x0 xs ih =>
    rcases List.nodup_cons.mp hX with ⟨hx0_not, hxs_nodup⟩
    simp only [List.map_cons, run_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx_in_xs
    · intro s
      exact run_map_id act colMove xs
        (fun x' hx' => hother x' (by simp [hx']) (fun h => hx0_not (h ▸ hx'))) (act s (colMove x))
    · intro s
      have hne : x0 ≠ x := fun h => hx0_not (h ▸ hx_in_xs)
      rw [hother x0 (by simp) hne s]
      exact ih hxs_nodup hx_in_xs (fun x' hx' hne' => hother x' (by simp [hx']) hne') s

/-- **Abstract Tube-Stage Action on Target Fibers (Lemma 2(b)).**
    On a target fiber `o = fiber x y` (with `x ∈ I`, `y ∈ Y`, `Y.Nodup`), if `buckets`
    partitions `I` so that `x` appears in a unique bucket `(v_x, X_{v_x})` (and `X_{v_x}`
    has no duplicates), then `tubeStageWord` acts on `o` identically to
    `conjWord y (choice v_x y) ++ [colMove x] ++ invWord inv (conjWord y (choice v_x y))`. -/
theorem tubeStage_on_target {Col Row Val Target α G : Type}
    (act : α → G → α) (inv : G → G) (hinv : HasInverses act inv)
    (colMove : Col → G)
    (conjWord : Row → Target → List G)
    (Y : List Row) (hY : Y.Nodup) (y : Row) (hy : y ∈ Y)
    (choice : Val → Row → Target)
    (buckets : List (Val × List Col))
    (x : Col) (vx : Val) (Xvx : List Col)
    (hbuck_mem : (vx, Xvx) ∈ buckets)
    (hx_in : x ∈ Xvx) (hXvx_nodup : Xvx.Nodup)
    (hunique_bucket : ∀ b ∈ buckets, x ∈ b.2 → b = (vx, Xvx))
    (hbuckets_nodup : buckets.Nodup)
    (hcol_other : ∀ b ∈ buckets, ∀ x' ∈ b.2, x' ≠ x → ∀ s, act s (colMove x') = s)
    (hconj_other : ∀ v, ∀ y' ∈ Y, y' ≠ y → ∀ s, run act s (conjWord y' (choice v y')) = s) :
    ∀ s, run act s (tubeStageWord inv colMove conjWord Y choice buckets) =
      run act s (conjWord y (choice vx y) ++ [colMove x] ++ invWord inv (conjWord y (choice vx y))) := by
  unfold tubeStageWord
  induction buckets with
  | nil => simp at hbuck_mem
  | cons b bs ih =>
    rcases List.nodup_cons.mp hbuckets_nodup with ⟨hb_not, hbs_nodup⟩
    simp only [List.map_cons, List.flatten_cons]
    simp only [List.mem_cons] at hbuck_mem
    rcases hbuck_mem with rfl | hmem_bs
    · -- `b = (vx, Xvx)` is the unique bucket containing `x`
      intro s
      rw [run_append]
      -- On the remaining buckets `bs`, `x` never appears, so each bucket acts as identity!
      have hrest : ∀ s', run act s'
          (bs.map fun (v, Xv) =>
            let B := blockConj conjWord Y (choice v)
            B ++ Xv.map colMove ++ invWord inv B).flatten = s' := by
        apply run_flatten_id
        intro w hw
        rcases List.mem_map.mp hw with ⟨⟨v, Xv⟩, hmem, rfl⟩
        intro s'
        apply run_conj_id_mid act inv hinv
        apply run_map_id
        intro x' hx'
        have hne : x' ≠ x := by
          intro heq
          subst heq
          have hb_eq := hunique_bucket (v, Xv) (by simp [hmem]) hx'
          exact hb_not (hb_eq ▸ hmem)
        exact hcol_other (v, Xv) (by simp [hmem]) x' hx' hne
      rw [hrest]
      -- Now evaluate the active bucket `(vx, Xvx)`:
      have hB : ∀ s', run act s' (blockConj conjWord Y (choice vx)) =
          run act s' (conjWord y (choice vx y)) :=
        run_blockConj_single act conjWord Y hY y hy (choice vx) (hconj_other vx)
      have hBinv : ∀ s', run act s' (invWord inv (blockConj conjWord Y (choice vx))) =
          run act s' (invWord inv (conjWord y (choice vx y))) := by
        intro s'
        apply run_word_injective hinv (conjWord y (choice vx y))
        dsimp only
        rw [run_invWord_left hinv, ← hB, run_invWord_left hinv]
      have hX : ∀ s', run act s' (Xvx.map colMove) = act s' (colMove x) :=
        run_map_single act colMove Xvx hXvx_nodup x hx_in
          (fun x' hx' hne => hcol_other (vx, Xvx) (by simp) x' hx' hne)
      rw [run_append, run_append, hB, hX, hBinv, run_append, run_append]
      rfl
    · -- `b ≠ (vx, Xvx)`, so `x ∉ b.2` and bucket `b` acts as identity!
      intro s
      rw [run_append]
      have hb_id : run act s (let B := blockConj conjWord Y (choice b.1);
          B ++ b.2.map colMove ++ invWord inv B) = s := by
        apply run_conj_id_mid act inv hinv
        apply run_map_id
        intro x' hx'
        have hne : x' ≠ x := by
          intro heq
          subst heq
          have hb_eq := hunique_bucket b (by simp) hx'
          exact hb_not (hb_eq.symm ▸ hmem_bs)
        exact hcol_other b (by simp) x' hx' hne
      rw [hb_id]
      exact ih hmem_bs
        (fun b' hb' => hunique_bucket b' (by simp [hb']))
        hbs_nodup
        (fun b' hb' => hcol_other b' (by simp [hb'])) s

/-- **Abstract Tube-Stage Action on Outside Components (Lemma 2(c)).**
    On any component `o` outside `{fiber x y | x ∈ I, y ∈ Y}`, the one-line
    **Disjoint-Support Isolation** property (`∀ x ∈ I, ∀ y ∈ Y, ∀ γ, a_x|_o = id ∨ B_{y,γ}|_o = id`)
    forces `tubeStageWord` to act identically to `I.map colMove` (for any partition
    `buckets` of `I`, i.e., `(buckets.map Prod.snd).flatten.Perm I`). -/
theorem tubeStage_outside {Col Row Val Target α G : Type}
    (act : α → G → α) (inv : G → G) (hinv : HasInverses act inv)
    (colMove : Col → G)
    (conjWord : Row → Target → List G)
    (I : List Col) (Y : List Row)
    (choice : Val → Row → Target)
    (buckets : List (Val × List Col))
    (hpart : (buckets.map Prod.snd).flatten.Perm I)
    (hcomm : PairwiseCommute act (I.map colMove))
    (hisol : ∀ x ∈ I, ∀ y ∈ Y, ∀ v,
      (∀ s, act s (colMove x) = s) ∨ (∀ s, run act s (conjWord y (choice v y)) = s)) :
    ∀ s, run act s (tubeStageWord inv colMove conjWord Y choice buckets) =
      run act s (I.map colMove) := by
  -- Dichotomy: either EVERY `x ∈ I` fixes `act`, or SOME `x₀ ∈ I` moves some state
  -- (in which case EVERY `conjWord y (choice v y)` fixes `act`!).
  by_cases hall : ∀ x ∈ I, ∀ s, act s (colMove x) = s
  · -- Case 1: `colMove x` fixes `act` for all `x ∈ I`.
    intro s
    have hrhs : run act s (I.map colMove) = s := run_map_id act colMove I hall s
    rw [hrhs]
    unfold tubeStageWord
    apply run_flatten_id
    intro w hw
    rcases List.mem_map.mp hw with ⟨⟨v, Xv⟩, hmem, rfl⟩
    intro s'
    apply run_conj_id_mid act inv hinv
    apply run_map_id
    intro x hx
    have hxI : x ∈ I := by
      apply hpart.subset
      exact List.mem_flatten.mpr ⟨Xv, List.mem_map.mpr ⟨(v, Xv), hmem, rfl⟩, hx⟩
    exact hall x hxI
  · -- Case 2: some `x₀ ∈ I` acts nontrivially, so every `B(v)` acts as identity!
    have hB_id : ∀ v s, run act s (blockConj conjWord Y (choice v)) = s := by
      intro v s
      unfold blockConj
      apply run_flatten_id
      intro w hw
      rcases List.mem_map.mp hw with ⟨y, hy, rfl⟩
      -- From `¬ hall`, extract `x₀ ∈ I` and `s₀` with `act s₀ (colMove x₀) ≠ s₀`
      have hex : ∃ x₀ ∈ I, ¬ (∀ s', act s' (colMove x₀) = s') := by
        exact Classical.not_forall.mp hall |> fun ⟨x₀, hx₀⟩ =>
          ⟨x₀, Classical.not_imp.mp hx₀⟩
      rcases hex with ⟨x₀, hx₀I, hnt⟩
      rcases hisol x₀ hx₀I y hy v with hfix | hconj
      · exact absurd hfix hnt
      · exact hconj
    -- Since every `B(v)` acts as identity, `tubeStageWord` acts as `(buckets.map Prod.snd).flatten.map colMove`
    have hstrip : ∀ (bs : List (Val × List Col)) (s : α),
        run act s (tubeStageWord inv colMove conjWord Y choice bs) =
        run act s ((bs.map Prod.snd).flatten.map colMove) := by
      intro bs
      induction bs with
      | nil => intro s; rfl
      | cons b tl ih =>
        intro s
        unfold tubeStageWord
        simp only [List.map_cons, List.flatten_cons, List.map_append]
        rw [run_append, run_conj_id_left act inv hinv _ _ (hB_id b.1) s, run_append]
        exact ih _
    intro s
    rw [hstrip buckets s]
    exact run_perm_of_pairwiseCommute act (hpart.map colMove) hcomm s

/-- **Box Compensation Theorem:** applying `T` stage words (each acting as `I.map colMove`
    on an outside component `o`) followed by `compExp T e` copies of `I.map colMove`
    acts as the exact identity on `o`, for any move order `e ≥ 1`. -/
theorem box_compensation_outside {Col α G : Type}
    (act : α → G → α) (colMove : Col → G) (e : Nat) (he : 0 < e)
    (I : List Col)
    (hcomm : PairwiseCommute act (I.map colMove))
    (hord : ∀ g ∈ I.map colMove, ∀ s, run act s (repWord [g] e) = s)
    (stages : List (List G))
    (hstages : ∀ w ∈ stages, ∀ s, run act s w = run act s (I.map colMove)) :
    ∀ s, run act s (stages.flatten ++ repWord (I.map colMove) (compExp stages.length e)) = s := by
  have hflat : ∀ (ws : List (List G)) (_ : ∀ w ∈ ws, ∀ s, run act s w = run act s (I.map colMove))
      (s : α), run act s ws.flatten = run act s (repWord (I.map colMove) ws.length) := by
    intro ws
    induction ws with
    | nil => intro _ s; rfl
    | cons w tl ih =>
      intro hws s
      rw [List.flatten_cons, run_append, hws w (by simp) s]
      rw [ih (fun w' hw' => hws w' (by simp [hw']))]
      have hlen : (w :: tl).length = 1 + tl.length := by simp [Nat.add_comm]
      rw [hlen, repWord_add, run_append]
      simp [repWord]
  intro s
  rw [run_append, hflat stages hstages s, ← run_append, ← repWord_add]
  have hdvd : e ∣ (stages.length + compExp stages.length e) :=
    Nat.dvd_of_mod_eq_zero (add_compExp_mod_eq_zero stages.length e he)
  rcases hdvd with ⟨q, hq⟩
  rw [hq, Nat.mul_comm]
  exact run_repWord_mul act (I.map colMove) e
    (run_repWord_comm_order act e (I.map colMove) hcomm hord) q s

/-- **Controlled-Leakage Tube-Stage Compensation (Option B for Theorem 2.5):**
    In a component-decomposed puzzle with component index `o : Comp`, suppose
    disjoint-support isolation holds for every *protected* component `o` (i.e., every
    `o ∉ Target ∪ Leakage`, which includes `O_pre` and every interior fiber of every
    other box `b' ≠ b`, while permitting arbitrary leakage inside `Leakage ⊆ O_post`).
    Then executing any list of `T` tube stages followed by `compExp T e` copies of the
    bare parallel block `I.map colMove` acts as the exact identity on every protected
    component `o`. -/
theorem box_compensation_outside_mod_leakage
    {Comp Col Row Val Target G : Type}
    (State : Comp → Type)
    (act : ∀ o, State o → G → State o)
    (inv : G → G)
    (hinv : ∀ o, HasInverses (act o) inv)
    (colMove : Col → G) (e : Nat) (he : 0 < e)
    (conjWord : Row → Target → List G)
    (I : List Col)
    (Protected : Comp → Prop)
    (hcomm : ∀ o, Protected o → PairwiseCommute (act o) (I.map colMove))
    (hord : ∀ o, Protected o → ∀ g ∈ I.map colMove, ∀ s, run (act o) s (repWord [g] e) = s)
    (hiso : ∀ o, Protected o → ∀ x ∈ I, ∀ y γ,
      (∀ s, act o s (colMove x) = s) ∨ (∀ s, run (act o) s (conjWord y γ) = s))
    (stageSpecs : List (List Row × (Val → Row → Target) × List (Val × List Col)))
    (hparts : ∀ spec ∈ stageSpecs, List.Perm (spec.2.2.map Prod.snd).flatten I) :
    let stages := stageSpecs.map (fun spec => tubeStageWord inv colMove conjWord spec.1 spec.2.1 spec.2.2)
    ∀ o, Protected o → ∀ s,
      run (act o) s (stages.flatten ++ repWord (I.map colMove) (compExp stages.length e)) = s := by
  intro stages o ho s
  apply box_compensation_outside (act o) colMove e he I (hcomm o ho) (hord o ho) stages
  intro w hw s'
  rcases List.mem_map.mp hw with ⟨spec, hspec, rfl⟩
  exact tubeStage_outside (act o) inv (hinv o) colMove conjWord I spec.1 spec.2.1 spec.2.2
    (hparts spec hspec) (hcomm o ho)
    (fun x hx y _ v => hiso o ho x hx y (spec.2.1 v y)) s'

/-- **Automatic Fiber Independence Lower Bound:** if for every prescribed target
    projection `y ∈ Targets` (duplicate-free list of target fiber states) there is a
    word `W` bringing any state with projection `y` back to `u₀`—more directly,
    mapping `y ↦ u₀` under a `run`-equivariant projection `proj : Ω → FiberState`—then
    inverting `W` from the solved state `s₀` (with `proj s₀ = u₀`) reaches a state
    whose projection is `y`. Hence `Targets.length ≤ Ω.length`! -/
theorem box_reverse_independence {Ω FiberState G : Type}
    (act : Ω → G → Ω) (inv : G → G)
    (fAct : FiberState → G → FiberState) (hfInv : HasInverses fAct inv)
    (proj : Ω → FiberState)
    (hequiv : ∀ s g, proj (act s g) = fAct (proj s) g)
    (s₀ : Ω) (u₀ : FiberState) (hs₀ : proj s₀ = u₀)
    (Targets : List FiberState) (hT : Targets.Nodup)
    (hsolve : ∀ y ∈ Targets, ∃ w : List G, run fAct y w = u₀)
    (Reach : List Ω)
    (hReach : ∀ w : List G, run act s₀ w ∈ Reach) :
    Targets.length ≤ Reach.length := by
  have hequiv_word : ∀ (w : List G) (s : Ω), proj (run act s w) = run fAct (proj s) w := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons g gs ih => intro s; simp [run_cons, ih, hequiv]
  -- Every `y ∈ Targets` lies in `Reach.map proj`
  have hsub : ∀ y ∈ Targets, y ∈ Reach.map proj := by
    intro y hy
    rcases hsolve y hy with ⟨w, hw⟩
    refine List.mem_map.mpr ⟨run act s₀ (invWord inv w), hReach (invWord inv w), ?_⟩
    rw [hequiv_word, hs₀]
    apply run_word_injective hfInv w
    dsimp only
    rw [run_invWord_left hfInv, hw]
  -- Pigeonhole on lists
  have hle : Targets.length ≤ (Reach.map proj).length := by
    generalize Reach.map proj = M at hsub ⊢
    clear act inv fAct hfInv proj hequiv s₀ u₀ hs₀ hsolve Reach hReach hequiv_word
    induction Targets generalizing M with
    | nil => exact Nat.zero_le _
    | cons a as ih =>
      rcases List.nodup_cons.mp hT with ⟨ha_not, has⟩
      have haM : a ∈ M := hsub a (by simp)
      rcases List.append_of_mem haM with ⟨l₁, l₂, rfl⟩
      have hsub' : ∀ x ∈ as, x ∈ l₁ ++ l₂ := by
        intro x hx
        have hxM := hsub x (by simp [hx])
        simp only [List.mem_append, List.mem_cons] at hxM ⊢
        rcases hxM with h1 | rfl | h2
        · exact Or.inl h1
        · exact absurd hx ha_not
        · exact Or.inr h2
      have ih_res := ih has (l₁ ++ l₂) hsub'
      simp only [List.length_cons, List.length_append] at ih_res ⊢
      omega
  simpa [List.length_map] using hle

end GeneralPuzzle
