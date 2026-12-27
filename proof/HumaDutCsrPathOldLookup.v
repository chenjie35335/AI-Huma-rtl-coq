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
From Huma Require Import HumaDutMoveTree.
From Huma Require Import HumaDutCsrPathOldTree HumaDutCsrPathOldLaunch HumaDutCsrPathOldBound HumaDutSpecZero HumaDutGprPositiveFlow HumaDutGprPermitFlow.
Module CsrPathOldLookup.
Import StateNextMuxTree MoveTree CsrPathOldTree.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Variable i:nat.
Let a:=word st (id (addr i)).
Hypothesis Addr:good d st 6 (op (addr i)) a.
Lemma compare k l : (k<33)%nat -> drives l 1 (sel i k) ->
 PhysicalGuard.read d st (id l) (a =? Z.of_nat k).
Proof.
 intros K D. destruct Addr as [A R].
 apply (compute _ _ H _ _ _ _ _ _ D).
 destruct k as [|k].
 - cbn [sel]. unfold ev,RV.resize,RV.cast,not5;cbn [evalExpr];unfold ev in R; rewrite R.
   change (value 1 (Z.land ((Z.b2z ((a mod 2^6) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (a =? 0))).
   rewrite (Z.mod_small _ _ A). destruct (a =? 0);reflexivity.
 - unfold sel,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in R. rewrite R.
   set (n:=Z.of_nat (S k)).
   change (value 1 (Z.land ((Z.b2z ((a mod 2^6) =? (n mod 2^6)) mod 2) mod 2) 1)
          = value 1 (Z.b2z (a =? n))).
   rewrite (Z.mod_small n (2^6) ltac:(lia)), (Z.mod_small _ _ A).
   destruct (a =? n);reflexivity.
Qed.
Let v:=word st (id (slot (Z.to_nat a))).
Lemma combine l x y (u w:bool) :
 drives l 7 (VExprBinOp VBinBOr (op x) (op y)) ->
 good d st 7 (op x) (if u then v else 0) ->
 good d st 7 (op y) (if w then v else 0) ->
 good d st 7 (op l) (if u || w then v else 0).
Proof.
 intros D [X A] [Y B].
 assert (E:Z.lor (if u then v else 0) (if w then v else 0)=(if u || w then v else 0))
   by (destruct u,w;cbn;now rewrite ?Z.lor_diag,?Z.lor_0_r).
 rewrite <- E. split;[rewrite E;destruct u,w;assumption|].
 apply (compute _ _ H _ _ _ _ _ _ D).
 apply resize_same;[lia|rewrite E;destruct u,w;assumption|].
 unfold ev in *. cbn [evalExpr]. rewrite A,B.
 set (p:=if u then v else 0). set (q:=if w then v else 0).
 change (value 7 (Z.lor (p mod 2^7 mod 2^7) (q mod 2^7 mod 2^7)) = value 7 (Z.lor p q)).
 unfold p,q. now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma run tr:CsrPathOldTree.wired (row_at cells) i tr ->
 good d st 7 (op (root tr))
   (if existsb (fun k=>a =? Z.of_nat k) (indices tr) then v else 0).
Proof.
 induction tr as [o l k|o x X y Y].
 - intros (K & T & U & D).
   pose proof (compare _ _ K U) as C.
   pose proof (StateNextMerge.masked_pin _ _ H o (op (slot k)) (op l)
    (word st (id (slot k))) (a =? Z.of_nat k) D
    (PhysicalPc.get d st H _ _ _ _ T) C) as V.
   cbn [indices existsb]. rewrite orb_false_r.
   destruct (a =? Z.of_nat k) eqn:J;[|exact V].
   apply Z.eqb_eq in J. unfold v. rewrite J,Nat2Z.id. exact V.
 - intros (D & L & R). cbn [indices]. rewrite existsb_app. exact (combine _ _ _ _ _ D (X L) (Y R)).
Qed.
End Run.
Definition rd st i:=word st (id (addr i)).
Definition mapped st r:=word st (id (slot (Z.to_nat r))).
Lemma range init env s j i:
 DutTrace.legal init env s (S j) -> (i<8)%nat ->
 let st:=fst(s (S j)) in GprPermitFlow.db st i=1 -> StateNextInput.disabled st i=false ->
 0<rd st i<33.
Proof.
 intros L I st P F.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (B:0<=rd st i<2^6) by exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ (proj1 (proj2 (cert i I))))).
 assert (X:GprPositiveFlow.db GprPositiveFlow.Fp st i=0).
 { assert (E:id (StateNextFresh.fp (StateNextFresh.port i))=GprPositiveFlow.dec GprPositiveFlow.Fp i)
    by (do 8 (destruct i;[reflexivity|]);lia).
   pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (proj1 (StateNextInput.ports_ok _ I)))) as D.
   fold st in D. unfold StateNextInput.disabled,flag in F. apply Z.eqb_neq in F.
   change (StqWrite.cut (word st (GprPositiveFlow.dec GprPositiveFlow.Fp i)) 0 1=0).
   rewrite <-E,StqWrite.cut_zero,(Z.mod_small _ _ D) by lia. lia. }
 assert (A:GprPositiveFlow.db GprPositiveFlow.Rd st i=rd st i).
 { assert (Y:GprPositiveFlow.dec GprPositiveFlow.Rd i=id (addr i)) by (do 8 (destruct i;[reflexivity|]);lia).
   change (StqWrite.cut (word st (GprPositiveFlow.dec GprPositiveFlow.Rd i)) 0 6=rd st i).
   rewrite Y,StqWrite.cut_zero by lia. exact (Z.mod_small _ _ B). }
 pose proof (SpecZero.decoded _ _ _ _ _ L I P X) as N. pose proof (CsrPathOldBound.decoded _ _ _ _ _ L I P X) as U.
 fold st in N,U. rewrite A in N,U. lia.
Qed.
Theorem lookup d st i: observed d st -> (i<8)%nat -> 0<rd st i<33 ->
 CsrPathOldLaunch.prior st i=mapped st (rd st i).
Proof.
 intros H I B. destruct (cert _ I) as (R&W&U&D).
 pose proof (run d st H i (PhysicalPc.get _ _ H _ _ _ _ W) _ D) as T.
 rewrite U in T. fold (rd st i) in T.
 assert (X:existsb (fun n=>rd st i =? Z.of_nat n) (seq 0 33)=true).
 { apply existsb_exists. exists (Z.to_nat (rd st i)). split;[apply in_seq;lia|apply Z.eqb_eq;lia]. }
 rewrite X in T. unfold CsrPathOldLaunch.prior. rewrite <-R,(MatchFtqBus.same _ _ _ _ _ T). reflexivity.
Qed.
End CsrPathOldLookup.
