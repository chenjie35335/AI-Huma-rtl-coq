From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutNpcNextMux HumaDutIrqPolicy HumaDutIrqExact
 HumaDutCsrIrq HumaDutLdStep HumaDutRdStep HumaDutRedirect HumaDutDirectTrap
 HumaDutRedirectStep.
From Huma Require Import HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextStep.
From Huma Require Import HumaDutNpcNextControl HumaDutNpcNextBru HumaDutNpcNextCond HumaDutStq.
From Huma Require Import HumaDutNpcNextHistory HumaDutNpcNextRead HumaDutNpcNextTable
  HumaDutNpcNextPacket HumaDutNpcNextPort HumaDutNpcNextStage HumaDutNpcNextCapture
  HumaDutPrfEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcNextReplay HumaDutReadZero HumaDutWbRobRest HumaDutWbRobEdge
 HumaDutWbRobRetained HumaDutWbRobCapture HumaDutWbRobHistory HumaDutRobDoneProgress
 HumaDutSqNextReplay HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutRetire HumaDutInput.
From Huma Require Import HumaDutMatchDispatch.
From Huma Require Import HumaDutNpcNextExpect HumaDutWbRobOrigin HumaDutWbRobExpected HumaDutWbRobIngress HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutStqFastTypeQSend HumaDutStqFastTypeQDecoded HumaDutStqWrite HumaDutStqUpdate HumaDutLdOwnerClass.
Module StqFastTypeQWait.
Import ReadZero MatchDispatch NpcNextExpect.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma bit3 r q : wired r q -> pick st 5 (f21 r)=6 -> flag st (id (store q))=true ->
  group (pick st 3 (f18 r)) = true /\ Z.testbit (pick st 3 (f18 r)) 2=true.
Proof.
  intros (X&Y&K&E4&E1&E2&E18&P&J&D&U&A&C&L&F&G&M) V S.
  rewrite X in V. rewrite Y. change (word st (id (kind q))=6) in V.
  pose proof (get _ _ H _ _ _ _ K) as Z0.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 4 E4 ltac:(lia) Z0) as R4.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 1 E1 ltac:(lia) Z0) as R1.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 2 E2 ltac:(lia) Z0) as R2.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 18 E18 ltac:(lia) Z0) as R18.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ P R4 R1) as B1.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ J B1 R2) as B2.

  assert (W:(word st (id (kind q)) =? 18) = false) by (apply Z.eqb_neq;intro W;rewrite W in V;discriminate).
  rewrite W in R18.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C R18 (tap_bit _ _ H _ _ _ A)) as R.
  pose proof (tap_bit _ _ H _ _ _ D) as T.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ U B2 T) as Q.
  rewrite S,orb_true_r in Q.
  pose proof (tap_bit _ _ H _ _ _ L) as O.
  set (x:=flag st (id (lsb q))) in *.
  set (s:=flag st (id (store q))) in *.
  assert (I:rd d st (id (partial q)) = value 3 (if x then 3 else 2)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ F).
    unfold ev,ReadZero.op,join,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in Q,O. rewrite Q,O. destruct x;reflexivity. }
  assert (N:rd d st (id (high q)) = value 3 (if s then if x then 7 else 6 else if x then 3 else 2)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
    unfold ev,ReadZero.op,low2,tap_expr,ReadZero.t,join,node,RV.resize,RV.cast. cbn [evalExpr offset key].
    unfold PhysicalGuard.read in T. unfold rd in I. rewrite T,I. destruct x,s;reflexivity. }
  assert (Z1:rd d st (id (result q)) = value 3 (if s then if x then 7 else 6 else if x then 3 else 2)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ M).
    unfold ev,ReadZero.op,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in R. unfold rd in N. rewrite R,N. destruct x,s;reflexivity. }
  rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ M))) in Z1.
  change (group (word st (id (result q))) = true /\ Z.testbit (word st (id (result q))) 2 = true).
  unfold word. rewrite Z1. change (s=true) in S. rewrite S. destruct x;split;reflexivity.
Qed.
End Run.
Definition store_dummy:=(Route (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Definition route_at i:=nth i routes (hd store_dummy routes).
Lemma wires i : (i<8)%nat -> wired (WbRobIngress.lane i) (route_at i) /\
 id (store (route_at i)) = Stq.id (StqFastTypeQSend.store i).
Proof.
 intro I. pose proof checked as T.
 assert (P:forall xs ys k,(k<List.length xs)%nat -> Forall2 wired xs ys ->
    wired (nth k xs lane0) (nth k ys (hd (store_dummy) routes))).
 { intros xs ys k N F. revert k N. induction F;intros [|k] J;try (cbn in J;lia).
   - exact H.
   - apply IHF;cbn in J;lia. }
 split;[exact (P dispatch routes i I T)|]. do 8 (destruct i;[reflexivity|]);lia.
Qed.
Lemma allocated d st n i : observed d st -> (n<128)%nat -> (i<8)%nat ->
 StqFastTypeQLink.choice st n=Some i -> StqFastTypeQOrigin.kind st i=6 ->
 let v:=WbRobCapture.allocated st (WbRobEdge.entry n) in group v=true /\ Z.testbit v 2=true.
Proof.
 intros H N I C K.
 destruct (StqFastTypeQDecoded.checked _ I) as (T&U&_&E&R&_).
 pose proof (LdOwnerClass.eq5 _ _ H _ _ 6 T ltac:(lia) E) as X.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ R X (StqWrite.flagbit _ _ H _ U)) as V.
 rewrite (WbRobExpected.mux d st _ H N). unfold WbRobOrigin.choice.
 unfold StqFastTypeQLink.choice in C. rewrite (WbRobIngress.chosen _ _ n H),C. cbn [option_map].
 destruct (wires _ I) as [B Y]. apply (bit3 _ _ H _ _ B K). rewrite Y.
 rewrite (proj1 (StqFastTypeQDecoded.links _ _ I)) in K.
 rewrite (ReadRoute.bit_value _ _ _ _ V),K. reflexivity.
Qed.
End StqFastTypeQWait.
