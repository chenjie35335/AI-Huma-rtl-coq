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
From Huma Require Import HumaDutMoveRaw HumaDutMoveFlow HumaDutMoveShape HumaDutMoveLatch HumaDutMoveSample
 HumaDutStateNextInput HumaDutMatchDecodeBus HumaDutMatchPipeEdge HumaDutSpecZero HumaDutGprPermit HumaDutMatchExtract.
Module CsrPathOldMove.
Import StqFastTypeTree StqFastTypeGate StqFastTypeEval MoveRaw.
Lemma read d st i:observed d st -> (i<8)%nat -> 0<=word st (id (out (lane i)))<32.
Proof.
 intros H I. set (x:=StqFastTypePins.port i). set (q:=queue x).
 destruct (StqFastTypePins.each i I) as (Q & T & A & _).
 fold x q in Q,T,A. destruct (checked i I) as (M & D & _). fold x q in M,D.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 assert (G:proper 1 (t (root (bits x)) 22 9)) by (split;[exact U|cbn [t offset size];lia]).
 destruct (good_tap d st H 5 (t q 43 26) ltac:(lia)
  ltac:(split;[exact Q|cbn [t offset size];lia])) as [B Y].
 set (r:=pick st 5 (t q 43 26)) in *.
 assert (S:good d st 6 (source_reg q) r).
 { split;[lia|]. pose proof (join_value d st 1 5 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl Y) as J.
   unfold parts in J. rewrite Zmod_0_l,Z.shiftl_0_l,Z.lor_0_l,(Z.mod_small _ _ B) in J by lia. exact J. }
 assert (Lit:good d st 6 (RV.lit 6 0) 0) by (split;[lia|reflexivity]).
 set (u:=if pick st 1 (t (root (bits x)) 22 9)=?1 then 0 else r) in *.
 assert (X:0<=u<32) by (unfold u;destruct (_=?_);lia).
 assert (R:ev d st (op (mid (lane i)))=value 6 u).
 { apply (compute _ _ H _ _ _ _ _ _ M).
   apply Pack.resize_same;[lia|lia|].
   destruct (good_tap _ _ H 1 _ ltac:(lia) G) as [J J0].
   unfold ev. cbn [evalExpr]. fold (ev d st). rewrite J0,(proj2 S).
   destruct (bool1 _ J) as [c W]. unfold u. rewrite W.
   destruct c;[reflexivity|].
   assert (N:r=Z.of_nat (Z.to_nat r)) by lia. rewrite N. assert (J1:(Z.to_nat r<32)%nat) by lia. remember (Z.to_nat r) as n. do 32 (destruct n;[reflexivity|]). lia. }
 set (b:=accepts st q) in *.
 assert (L:good d st 6 (op (out (lane i))) (if b then u else 0)).
 { split;[destruct b;lia|]. apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|destruct b;lia|].
   unfold ev,band,dup,op,join,node,RV.cast in *. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in V. cbn [evalExpr] in R. rewrite R,V.
   destruct b.
   - change (value 6 (Z.land (u mod 2^6 mod 2^6) (Z.ones 6))=value 6 u).
     now rewrite Z.land_ones,!Z.mod_mod,Z.mod_small by lia.
   - change (value 6 (Z.land (u mod 2^6 mod 2^6) 0)=value 6 0). now rewrite Z.land_0_r. }
 rewrite (MatchFtqBus.same _ _ _ _ _ L). destruct b;lia.
Qed.
Lemma decoded init env s j i :
 DutTrace.legal init env s (S j) -> (i<8)%nat -> 0<=MoveFlow.db (fst(s (S j))) i<32.
Proof.
 induction j as [|j IH];intros L I;rewrite (MoveFlow.latchD _ _ _ _ _ L I).
 - rewrite (GprPermit.reset0 _ _ _ _ L). lia.
 - destruct (MatchDecodeBus.powered _);[|lia]. pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (MatchDecodeBus.take_decode _);[|exact (IH P I)].
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. pose proof (read _ _ _ H I) as V.
   change (0<=StqWrite.cut (word (fst(s (S j))) (id (out (lane i)))) 0 6<32).
   rewrite StqWrite.cut_zero,Z.mod_small by lia. exact V.
Qed.
Lemma alias init env s j i:
 DutTrace.legal init env s (S j) -> (i<8)%nat ->
 let st:=fst(s (S j)) in StateNextInput.elim st i=true ->
 exists r,0<r<32 /\ StateNextInput.bypass st i=MoveSample.map_at (fst(s j)) r.
Proof.
 intros L I st X. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (MoveShape.forced _ _ H _ I X)) as N.
 pose proof (decoded _ _ _ _ _ L I) as B. fold st in B,N.
 exists (MoveFlow.db st i). split;[lia|].
 unfold st. rewrite (MoveLatch.bits _ _ _ _ _ L I). apply (MoveSample.lookup _ _ _ _ _ L I).
 rewrite <- (MoveLatch.bits _ _ _ _ _ L I). fold st. lia.
Qed.
End CsrPathOldMove.
