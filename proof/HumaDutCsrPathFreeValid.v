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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextMux HumaDutStateNextArray HumaDutStateNextWindow HumaDutStateNextDepth.
From Huma Require Import HumaDutCsrPathFreeTag.
Module CsrPathFreeValid.
Import StateNextGrant StateNextMuxTree CsrPathFreeTag.
Definition lanes:=[
 [L 175493 405 11;L 175500 419 400;L 175509 439 463;L 175517 452 626;L 175525 465 11;L 175534 477 110;L 175541 487 91;L 175550 502 815];
 [L 175657 405 12;L 175667 419 401;L 175674 439 464;L 175682 452 627;L 175691 465 12;L 175698 477 111;L 175707 487 92;L 175715 502 816];
 [L 175823 405 13;L 175833 419 402;L 175841 439 465;L 175849 452 628;L 175855 465 13;L 175865 477 112;L 175872 487 93;L 175881 502 817];
 [L 175989 405 14;L 175998 419 403;L 176006 439 466;L 176014 452 629;L 176022 465 14;L 176031 477 113;L 176039 487 94;L 176047 502 818];
 [L 176153 405 15;L 176162 419 404;L 176170 439 467;L 176177 452 630;L 176186 465 15;L 176194 477 114;L 176203 487 95;L 176211 502 819];
 [L 176320 405 16;L 176327 419 405;L 176334 439 468;L 176344 452 631;L 176351 465 16;L 176361 477 115;L 176369 487 96;L 176377 502 820];
 [L 176485 405 17;L 176493 419 406;L 176501 439 469;L 176508 452 632;L 176518 465 17;L 176526 477 116;L 176534 487 97;L 176543 502 821];
 [L 176650 405 18;L 176658 419 407;L 176667 439 470;L 176674 452 633;L 176684 465 18;L 176692 477 117;L 176701 487 98;L 176707 502 822]].
Definition pin i k:=nth k (nth i lanes []) none.
Definition valid i:=nth i [175558;175724;175889;176054;176218;176386;176550;176717] 0.
Definition packet i :=
 let e k:=op(pin i k) in let pair k:=join 2 1 (e (S k)) (e k) in
 let four k:=join 4 2 (pair (S(S k))) (pair k) in join 8 4 (four 4%nat) (four O).
Lemma line_ok i:(i<8)%nat ->
 row_at cells 503 (707+2*i)=Some (assignment (valid i) 1 (VExprUniOp VUniOr (packet i))).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Definition wired f i k:=WbRobMask.eqn_at f (pin i k) 1
 (VExprBinOp VBinBAnd (tap_expr 1 (part k i)) (op (available (line k)))).
Fixpoint seek tr k :=match tr with
 | Leaf _ s h=>if Nat.eqb h k then Some s else None
 | Join _ a b=>match seek a k with Some x=>Some x|None=>seek b k end end.
Lemma included tr i k : checked (row_at cells) i tr -> seek tr k=Some (pin i k) -> wired (row_at cells) i k.
Proof.
 induction tr as [o s h|o a X b Y].
 - intros (_&_&U&_). cbn [seek]. destruct (Nat.eqb h k) eqn:E;[|discriminate].
   apply Nat.eqb_eq in E. subst h. intro Q. inversion Q;subst. exact U.
 - intros (_&A&B). cbn [seek]. destruct (seek a k);[exact (X A)|exact (Y B)].
Qed.
Lemma pins i k:(i<8)%nat -> (k<8)%nat -> wired (row_at cells) i k.
Proof.
 intros I K. apply (included _ _ _ (proj2 (correct _ I))).
 do 8 (destruct i;[do 8 (destruct k;[reflexivity|]);lia|]);lia.
Qed.
Theorem granted d st i : observed d st -> (i<8)%nat -> flag st (valid i)=true ->
 exists k,(k<8)%nat /\ pick st i k=true.
Proof.
 intros H I V.
 destruct (existsb (pick st i) (seq 0 8)) eqn:E.
 - apply existsb_exists in E as (k&K&T). exists k. split;[apply in_seq in K;lia|exact T].
 - assert (F:forall k,(k<8)%nat -> rd d st (id (pin i k))=value 1 0).
   { intros k K. pose proof (StateNextMux.admitted _ _ H _ _ _ I K (pins _ _ I K)) as P.
     fold (pick st i k) in P. destruct (pick st i k) eqn:Q;[|exact P].
     exfalso. enough (existsb (pick st i) (seq 0 8)=true) by congruence.
     apply existsb_exists. exists k. split;[apply in_seq;lia|exact Q]. }
   assert (X:PhysicalGuard.read d st (valid i) false).
   { apply (compute _ _ H _ _ _ _ _ _ (line_ok _ I)).
     unfold ev,packet,join,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in F.
     repeat rewrite F by lia. reflexivity. }
   rewrite (ReadRoute.bit_value _ _ _ _ X) in V. discriminate.
Qed.
End CsrPathFreeValid.
