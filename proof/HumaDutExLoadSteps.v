From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutExLoadMux
  HumaDutExLoadResponse HumaDutExLoadFlops.
Module ExLoadSteps.
Import Select StqPack ExLoadRob.
Local Opaque array.
Record stage := Stage { trigger : link; fresh : link; selected : link; padding : link; wrapped : link }.
Definition clear st := flag st 176959.
Definition fallback xs := match xs with
  | [] => expr array
  | x::_ => op (wrapped x) end.
Definition choose x e :=
  atwidth (trigger x) 1 /\ atwidth (fresh x) 13312 /\
  input_at (id (padding x)) (ReadZero.page (padding x)) (idx (padding x)) /\
  drives (selected x) 13312 (VExprCond (op (trigger x)) (op (fresh x)) e) /\
  drives (wrapped x) 13312 (VExprCond (node 176959) (op (padding x)) (op (selected x))).
Fixpoint wired xs := match xs with
  | [] => True
  | x::tail => choose x (fallback tail) /\ wired tail end.
Fixpoint newest st xs : option Z := match xs with
  | [] => None
  | x::tail => if flag st (id (trigger x)) then Some (word st (id (fresh x))) else newest st tail end.
Definition recover st xs :=
  match newest st xs with Some x => x | None => pack st array end.
Definition last st xs := if clear st then Some 0 else newest st xs.
Section Trace.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis U : routed d st.
Local Notation G := (good d st).
Lemma stored b : ExLoadRob.ok b -> G (size b) (expr b) (pack st b).
Proof.
  intro O. split;[|exact (ExLoadRob.evaluate _ _ _ H O)].
  destruct b as [k w|a b].
  - destruct (ExLoadRob.known _ _ O) as [P [p [n N]]].
    exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ N)).
  - destruct (ExLoadRob.divide _ _ O) as [P [Q _]].
    exact (ArbBus.range _ _ _ _ (ExLoadRob.positive _ P) (ExLoadRob.positive _ Q)).
Qed.
Lemma no_clear : clear st = false -> PhysicalGuard.read d st 176959 false.
Proof.
  intro C. pose proof (tap_bit _ _ H 176959 288 209 ltac:(vm_compute;auto)) as T.
  unfold clear in C. now rewrite C in T.
Qed.
Lemma pass x e y : choose x e -> clear st = false -> G 13312 e y ->
  G 13312 (op (wrapped x)) (if flag st (id (trigger x)) then word st (id (fresh x)) else y).
Proof.
  intros (T & F & P & R & D) C B.
  pose proof (LoadLogic.mux _ _ H _ _ _ 13312 _ _ _ _ _ _ R ltac:(lia)
    (tap_bit _ _ H _ _ _ T) (PhysicalPc.get _ _ H _ _ _ _ F) B) as [V E].
  split;[exact V|]. apply (compute _ _ H _ _ _ _ _ _ D).
  apply Pack.resize_same;[lia|exact V|].
  pose proof (no_clear C) as K. destruct (U _ _ _ P) as [z Z0].
  unfold ev,op,node. cbn [evalExpr]. unfold PhysicalGuard.read in K. unfold rd in Z0.
  unfold ev,node in E. cbn [evalExpr] in E. now rewrite K,Z0,E.
Qed.
Lemma history xs : wired xs -> clear st = false -> G 13312 (fallback xs) (recover st xs).
Proof.
  induction xs as [|x xs IH];intros W C.
  - pose proof (stored _ registers) as V. rewrite total in V. exact V.
  - destruct W as [T W]. pose proof (pass _ _ _ T C (IH W C)) as A.
    unfold recover. cbn [newest]. destruct (flag st (id (trigger x)));exact A.
Qed.
Lemma final xs : wired xs ->
  drives ExLoadFlops.image 13312 (VExprCond (node 176959) (RV.lit 13312 0) (fallback xs)) ->
  word st (id ExLoadFlops.image) = match last st xs with Some x => x | None => pack st array end.
Proof.
  intros W R.
  assert (B:G 13312 (fallback xs) (match xs with [] => pack st array | x::_ => word st (id (wrapped x)) end)).
  { destruct xs as [|x xs].
    - pose proof (stored _ registers) as V. rewrite total in V. exact V.
    - destruct W as [(_ & _ & _ & _ & D) _]. exact (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)). }
  unfold last. destruct (clear st) eqn:C.
  - pose proof (tap_bit _ _ H 176959 288 209 ltac:(vm_compute;auto)) as A. fold (clear st) in A. rewrite C in A.
    exact (ExLoadResponse.conditional _ _ H _ 13312 _ _ _ _ 0 _ ltac:(lia) R A
      ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]) B).
  - exact (ExLoadResponse.conditional _ _ H _ 13312 _ _ _ _ 0 _ ltac:(lia) R (no_clear C)
      ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]) (history xs W C)).
Qed.
End Trace.
End ExLoadSteps.
