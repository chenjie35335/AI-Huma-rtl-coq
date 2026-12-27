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
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStateNextExclusive HumaDutResultCheck HumaDutResult.
From Huma Require Import HumaDutCsrPathFreeChoice HumaDutCsrPathSnapSelect.
From Huma Require Import HumaDutCsrPathSnapPins HumaDutStateNextCount HumaDutStateNextCounter
 HumaDutStateNextBalance HumaDutStateNextCounterPort HumaDutStateNextReusedTag HumaDutStateNextPushIndex.
From Huma Require Import HumaDutCsrPathRefPins HumaDutRobDoneTally HumaDutRobDoneDispatch HumaDutRobDoneCursor HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathRefEdge HumaDutStateNextPushPayload HumaDutCsrPathFreeClaim.
Module CsrPathRefVolume.
Import CsrPathRefEdge StateNextPushPayload RobTally.
(* Score is the additive inverse of a three-bit count, in [0,7].
   The step laws hold even for signed intermediate counts. *)
Definition score x:=(-x) mod 8.
Definition zero x:=x mod 8=?0.
Definition enter st i:=Reclaim.enabled st i && zero (refs st (Prf.preg st i) i).
Definition leave st i:=Reclaim.enabled st i && zero (refs st (released st i) (S i)).
Fixpoint volume (f:Z->Z) n :=
 match n with O=>0 | S j=>volume f j+score (f (Z.of_nat j)) end.
Definition state st i v:=refs st v i.
Definition mass st i:=volume (state st i) 128.
Definition gain x:=8*Z.b2z (zero x)-1.
Lemma inc x:score (x+1)=score x+gain x.
Proof.
 unfold score,gain,zero. destruct (Z.eqb_spec (x mod 8) 0);cbn [Z.b2z];
 pose proof (Z.div_mod x 8 ltac:(lia));pose proof (Z.mod_pos_bound x 8 ltac:(lia));
 pose proof (Z.div_mod (-x) 8 ltac:(lia));pose proof (Z.mod_pos_bound (-x) 8 ltac:(lia));
 pose proof (Z.div_mod (-(x+1)) 8 ltac:(lia));pose proof (Z.mod_pos_bound (-(x+1)) 8 ltac:(lia));lia.
Qed.
Lemma dec x:score (x-1)=score x-gain (x-1).
Proof. pose proof (inc (x-1)) as E. replace (x-1+1) with x in E by lia. lia. Qed.
Lemma bounded f n:0<=volume f n<=7*Z.of_nat n.
Proof. induction n as [|n IH];[cbn;lia|]. cbn [volume]. unfold score.
 pose proof (Z.mod_pos_bound (-f (Z.of_nat n)) 8 ltac:(lia));lia. Qed.
Lemma adjust f x delta n:0<=x ->
 volume (fun v=>f v + (if x=?v then delta else 0)) n =
 volume f n + (if x<?Z.of_nat n then score (f x+delta)-score (f x) else 0).
Proof.
 intro X. induction n as [|n IH];[cbn [volume];rewrite (proj2 (Z.ltb_ge x (Z.of_nat O)) ltac:(lia));lia|].
 cbn [volume]. rewrite IH. destruct (Z.eqb_spec x (Z.of_nat n)) as [E|E].
 - rewrite <-E. destruct (Z.ltb_spec x x),(Z.ltb_spec x (Z.of_nat (S n)));lia.
 - rewrite Z.add_0_r. destruct (Z.ltb_spec x (Z.of_nat n)),(Z.ltb_spec x (Z.of_nat (S n)));lia.
Qed.
Lemma step st i v:
 state st (S i) v=state st i v+
 (if Reclaim.enabled st i then if Prf.preg st i=?v then 1 else 0 else 0)+
 (if Reclaim.enabled st i then if released st i=?v then -1 else 0 else 0).
Proof.
 unfold state,refs,StateNextReusedTag.changes. cbn [tally].
 change (StateNextCount.ref st true v i) with (Reclaim.enabled st i && (Prf.preg st i=?v)).
 change (StateNextCount.ref st false v i) with (Reclaim.enabled st i && (released st i=?v)).
 destruct (Reclaim.enabled st i),(Prf.preg st i=?v),(released st i=?v);cbn [andb Z.b2z];lia.
Qed.
Lemma same f g n:(forall v,0<=v<Z.of_nat n -> f v=g v) -> volume f n=volume g n.
Proof. induction n;intro E;[reflexivity|]. cbn [volume]. rewrite IHn,E by (try lia;intros;apply E;lia). reflexivity. Qed.
Lemma combine a b c x y: a+(b+(8*x-1)-b)+(c-(8*y-1)-c)=a+8*(x-y).
Proof. lia. Qed.
Local Opaque volume.
Lemma change_slot st i:(i<8)%nat -> mass st (S i)=mass st i+8*(Z.b2z (enter st i)-Z.b2z (leave st i)).
Proof.
 intro I. unfold mass,enter,leave. destruct (Reclaim.enabled st i) eqn:E.
 2:{ replace (8*(Z.b2z (false && zero (refs st (Prf.preg st i) i))-Z.b2z (false && zero (refs st (released st i) (S i))))) with 0 by reflexivity. rewrite Z.add_0_r. apply same. intros v V. rewrite step,E;lia. }
 set (x:=Prf.preg st i). set (y:=released st i).
 assert (X:0<=x<128) by exact (bitSlice_bounds 95 102 (word st (Dest.row i))).
 assert (Y:0<=y<128) by exact (bitSlice_bounds 88 95 (word st (Dest.row i))).
 set (g:=fun v=>state st i v+(if x=?v then 1 else 0)).
 assert (V:forall v,state st (S i) v=g v+(if y=?v then -1 else 0)).
 { intro v. rewrite step,E. reflexivity. }
 assert (P:volume (state st (S i)) 128=volume (fun v=>g v+(if y=?v then -1 else 0)) 128)
   by (apply same;intros;apply V).
 rewrite P,(adjust g y (-1) _ ltac:(lia)),(proj2 (Z.ltb_lt y (Z.of_nat 128)) ltac:(lia)).
 assert (T:volume g 128=volume (state st i) 128+(score (state st i x+1)-score (state st i x))).
 { unfold g. rewrite adjust by lia. rewrite (proj2 (Z.ltb_lt x (Z.of_nat 128)) ltac:(lia)). reflexivity. }
 rewrite T,inc. replace (g y+ -1) with (g y-1) by lia. rewrite dec.
 replace (refs st y (S i)) with (g y-1) by (change (g y-1=state st (S i) y);rewrite V,Z.eqb_refl;lia).
 unfold gain,state. cbn [andb]. apply combine.
Qed.
Lemma packet st:mass st 8=mass st O+8*(tally (enter st) 8-tally (leave st) 8).
Proof.
 assert (G:forall n,(n<=8)%nat -> mass st n=mass st O+8*(tally (enter st) n-tally (leave st) n)).
 { induction n;intro N;[cbn [tally];lia|]. rewrite change_slot by lia. rewrite IHn by lia. cbn [tally];lia. }
 apply G;lia.
Qed.
End CsrPathRefVolume.
