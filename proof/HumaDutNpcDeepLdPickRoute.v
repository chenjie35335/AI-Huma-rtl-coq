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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadFinal HumaDutExLoadResponse
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdFlow HumaDutNpcDeepLdControl HumaDutExLoadBits HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdMask.
From Huma Require Import HumaDutNpcDeepLdEligible HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutNpcDeepLdCuts HumaDutNpcDeepLdPickMask HumaDutNpcDeepLdPickPrefix.
From Huma Require Import HumaDutNpcDeepLdPickRequest.
Module NpcDeepLdPickRoute.
Import ReadZero NpcDeepLdPickRequest NpcDeepLdPickMask.
Record arm:=Arm { n:nat; hit:link; lane:tap; avail:link; target:link }.
Definition p0:=[Arm 3 (L 95505 295 239) (t (L 95456 270 462) 4 3) (L 282682 296 558) (L 282680 484 38);
 Arm 2 (L 95503 268 124) (t (L 95449 251 331) 4 3) (L 282686 268 502) (L 282685 458 356);
 Arm 1 (L 95500 217 131) (t (L 95442 198 91) 4 3) (L 282692 221 652) (L 282691 433 460);
 Arm 0 (L 95498 190 98) (t (L 95435 167 85) 4 3) (L 282696 191 76) (L 282695 399 210)].
Definition p1:=[Arm 3 (L 95496 295 238) (t (L 95456 270 462) 4 2) (L 282701 296 557) (L 282700 484 39);
 Arm 2 (L 95493 268 123) (t (L 95449 251 331) 4 2) (L 282705 268 501) (L 282704 458 357);
 Arm 1 (L 95491 217 130) (t (L 95442 198 91) 4 2) (L 282709 221 651) (L 282708 433 461);
 Arm 0 (L 95489 190 97) (t (L 95435 167 85) 4 2) (L 282713 191 75) (L 282712 399 211)].
Definition p2:=[Arm 3 (L 95486 295 237) (t (L 95456 270 462) 4 1) (L 282718 296 556) (L 282717 484 40);
 Arm 2 (L 95484 268 122) (t (L 95449 251 331) 4 1) (L 282722 268 500) (L 282721 458 358);
 Arm 1 (L 95482 217 129) (t (L 95442 198 91) 4 1) (L 282728 221 650) (L 282727 433 462);
 Arm 0 (L 95480 190 96) (t (L 95435 167 85) 4 1) (L 282733 191 74) (L 282732 399 212)].
Definition p3:=[Arm 3 (L 95477 295 236) (t (L 95456 270 462) 4 0) (L 282737 296 555) (L 282736 484 41);
 Arm 2 (L 95475 268 121) (t (L 95449 251 331) 4 0) (L 282741 268 499) (L 282740 458 359);
 Arm 1 (L 95473 217 128) (t (L 95442 198 91) 4 0) (L 282745 221 649) (L 282744 433 463);
 Arm 0 (L 95470 190 95) (t (L 95435 167 85) 4 0) (L 282750 191 73) (L 282748 399 213)].

Definition enable (xs:list arm):RV.expr:=match xs with []=>RV.lit 1 0|x::_=>op (avail x) end.
Definition index (xs:list arm):RV.expr:=match xs with []=>RV.lit 6 0|x::_=>op (target x) end.
Definition bit_on st (xs:list arm):=match xs with []=>0|x::_=>word st (id (avail x)) end.
Definition pos st (xs:list arm):=match xs with []=>0|x::_=>word st (id (target x)) end.
Fixpoint wired xs:= match xs with
 | []=>True
 | x::ys=>(n x<4)%nat /\ proper 1 (lane x) /\
    drives (hit x) 1 (la (op (accept (n x))) (tap_expr 1 (lane x))) /\
    drives (avail x) 1 (VExprCond (op (hit x)) (RV.lit 1 1) (enable ys)) /\
    drives (target x) 6 (VExprCond (op (hit x)) (op (encoder (n x))) (index ys)) /\
    wired ys end.
Lemma cert : Forall wired [p0;p1;p2;p3].
Proof. do 4 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Definition ready xs := good d st 1 (enable xs) (bit_on st xs) /\ good d st 6 (index xs) (pos st xs) /\
 (bit_on st xs=1 -> NpcDeepLdAg.sent st (pos st xs)=true).
Theorem chooses xs : wired xs -> ready xs.
Proof.
 induction xs as [|x ys IH].
 - intros _. unfold ready. cbn [enable index pos bit_on]. split;[split;[lia|reflexivity]|].
   split;[split;[lia|reflexivity]|discriminate].
 - intros (J&P&T&U&V&A). destruct (IH A) as (B&C&D).
   destruct (signals _ J) as (_&_&E&K).
   pose proof (logical _ _ H _ _ _ _ _ T (tap_bit _ _ H _ _ _ (width_of _ _ _ K))
     (RobFlags.bit_at _ _ H _ P)) as R.
   pose proof (mux _ _ H _ _ _ _ _ _ _ _ 1 _ U ltac:(lia) R ltac:(split;[lia|reflexivity]) B) as S0.
   pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ V ltac:(lia) R (PhysicalPc.get _ _ H _ _ _ _ E) C) as S1.
   unfold ready. cbn [enable index pos bit_on].
   rewrite (ExLoadMux.write _ _ H (avail x) _ _ (width_of _ _ _ U) (proj2 S0)),
    (ExLoadMux.write _ _ H (target x) _ _ (width_of _ _ _ V) (proj2 S1)).
   split;[exact S0|]. split;[exact S1|]. destruct (flag st (id (accept (n x))) && _) eqn:X.
   + intros _. exact (NpcDeepLdPickRequest.valid _ _ H _ J (proj1 (andb_prop _ _ X))).
   + exact D.
Qed.
End Circuit.
End NpcDeepLdPickRoute.
