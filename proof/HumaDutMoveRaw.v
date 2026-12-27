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
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypeEval
 HumaDutStqFastTypePins HumaDutStqFastTypeFlow HumaDutStqFastTypeFault HumaDutStqFastTypeLink.
From Huma Require Import HumaDutMoveVector HumaDutNpc.
Module MoveRaw.
Import StqFastTypeTree StqFastTypeGate StqFastTypeEval.
Record pair:=Pair {out:link; mid:link}.
Definition pins:=[Pair (L 135173 508%nat 794%nat) (L 134846 506%nat 150%nat);
Pair (L 137673 508%nat 803%nat) (L 137338 506%nat 174%nat);
Pair (L 140155 509%nat 8%nat) (L 139867 506%nat 198%nat);
Pair (L 142685 509%nat 17%nat) (L 142411 506%nat 222%nat);
Pair (L 145208 509%nat 26%nat) (L 144949 506%nat 246%nat);
Pair (L 147769 509%nat 35%nat) (L 147448 506%nat 270%nat);
Pair (L 150264 509%nat 44%nat) (L 149931 507%nat 22%nat);
Pair (L 152753 509%nat 53%nat) (L 152465 507%nat 46%nat)].
Definition lane i:=nth i pins (Pair (L 0 0 0) (L 0 0 0)).
Definition source_reg q:=join 6 5 (RV.lit 1 0) (tap_expr 5 (t q 43 26)).
Definition dup e:=let a:=join 2 1 e e in join 6 4 a (join 4 2 a a).
Definition wired i :=
 let x:=StqFastTypePins.port i in let p:=lane i in
 drives (mid p) 6 (VExprCond (tap_expr 1 (t (root (bits x)) 22 9)) (RV.lit 6 0) (source_reg (queue x))) /\
 drives (out p) 6 (band (op (mid p)) (dup (op (valid x)))) /\
 id (queue x)=MatchDecodeBus.queue_key i.
Lemma checked i:(i<8)%nat -> wired i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split|]);lia. Qed.
Lemma read d st i : observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in
 code st q=19 -> accepts st q=true ->
 word st (id (out (lane i)))=pick st 5 (t q 43 26).
Proof.
 intros H I x q Code Ok.
 destruct (StqFastTypePins.each i I) as (Q & T & A & _).
 fold x q in Q,T,A. destruct (checked i I) as (M & D & _). fold x q in M,D.
 destruct (MoveVector.vector _ _ H _ Q _ T (MoveVector.pins _ I)) as (z & P & F).
 specialize (F Code). unfold MoveVector.allowed in F. apply negb_true_iff in F.
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 rewrite Ok in V.
 destruct (good_tap d st H 1 (t (root (bits x)) 22 9) ltac:(lia)
   ltac:(split;[exact U|cbn [t offset size];lia])) as [J G].
 assert (Z:pick st 1 (t (root (bits x)) 22 9)=0).
 { change (bitSlice (word st (id (root (bits x)))) 9 (9+1)=0).
   rewrite E,bitSlice_alt by lia. unfold bitSlice'. rewrite Z.testbit_eqb in F by lia.
   rewrite Z.eqb_neq in F. change (z/2^9 mod 2=0).
   pose proof (Z.mod_pos_bound (z/2^9) 2 ltac:(lia)). lia. }
 rewrite Z in G.
 destruct (good_tap d st H 5 (t q 43 26) ltac:(lia)
  ltac:(split;[exact Q|cbn [t offset size];lia])) as [B Y].
 set (r:=pick st 5 (t q 43 26)) in *.
 assert (R:ev d st (op (mid (lane i)))=value 6 r).
 { apply (compute _ _ H _ _ _ _ _ _ M).
   apply Pack.resize_same;[lia|lia|].
   unfold ev,source_reg,join,RV.cast in *. cbn [evalExpr sfbits]. rewrite G,Y.
   assert (N:r=Z.of_nat (Z.to_nat r)) by lia. rewrite N.
   assert (J0:(Z.to_nat r<32)%nat) by lia. remember (Z.to_nat r) as n.
   do 32 (destruct n;[reflexivity|]). lia. }
 assert (L:good d st 6 (op (out (lane i))) r).
 { split;[lia|]. apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|lia|].
   unfold ev,band,dup,op,join,node,RV.cast in *. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in V. cbn [evalExpr] in R. rewrite R,V.
   change (value 6 (Z.land (r mod 2^6 mod 2^6) (Z.ones 6))=value 6 r).
   now rewrite Z.land_ones,!Z.mod_mod,Z.mod_small by lia. }
 exact (MatchFtqBus.same _ _ _ _ _ L).
Qed.
End MoveRaw.
