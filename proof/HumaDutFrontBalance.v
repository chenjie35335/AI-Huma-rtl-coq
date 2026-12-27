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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextBarePhase HumaDutWalkNextBareStop HumaDutWalkNextBareActive.
Import WalkPhase.
From Huma Require Import HumaDutStq HumaDutWalkNextBareLive HumaDutFaCount HumaDutFaFlow HumaDutIqCount HumaDutPtabCount HumaDutMatchDecodeBus.
From Huma Require Import HumaDutCacheCount HumaDutFaSafe HumaDutIqCountEdge HumaDutPtabCountEdge
 HumaDutPtabCredit HumaDutPtabBound HumaDutPtabFlow HumaDutPtabPipeline HumaDutPtabIssue HumaDutMatchPipeEdge.
Module FrontBalance.
Import PtabCredit PtabBound MatchDecodeBus CacheCount.
Definition valid st :=
 Z.b2z (r0 st)<=FaCount.size st /\
 FaCount.size st + Z.b2z (pending st) + IqCount.size st <= used st.
Lemma sizes d st : observed d st ->
 0<=FaCount.size st /\ 0<=IqCount.size st /\ 0<=PtabCount.size st.
Proof.
 intro H. split;[exact (proj1 (proj1 (PhysicalPc.get _ _ H 260572 5 866 9 ltac:(vm_compute;auto))))|].
 split;[exact (proj1 (proj1 (PhysicalPc.get _ _ H 260591 5 866 28 ltac:(vm_compute;auto))))|
  exact (proj1 (proj1 (PhysicalPc.get _ _ H 268346 5 871 1083 ltac:(vm_compute;auto))))].
Qed.
Lemma prediction d st : observed d st -> used st<=15 -> Z.b2z (r0 st)<=FaCount.size st ->
 PtabCount.count st + Z.b2z (flag st 172921) =
 if PtabCount.clear st then 0 else used st-Z.b2z (FaCount.drop st)-Z.b2z (IqCount.take st).
Proof.
 intros H U R. destruct (PtabIssue.pins _ _ H) as [A B].
 pose proof (PtabFlow.permits st) as T. pose proof (PtabFlow.synchronized _ _ H) as Q.
 pose proof (FaFlow.dropped _ _ H) as D.
 destruct (sizes _ _ H) as (F&I&P).
 unfold PtabCount.count. rewrite B,<-Q.
 destruct (PtabCount.clear st) eqn:C.
 - rewrite A. destruct (PtabCount.take st);[destruct (T eq_refl);discriminate|].
   destruct (r0 st),(r1 st);reflexivity.
 - rewrite andb_true_r in A. rewrite A. cbn [negb]. rewrite andb_true_r.
   assert (Y:Z.b2z (PtabCount.take st)<=PtabCount.size st+Z.b2z (r1 st)).
   { pose proof (number (r1 st)). destruct (PtabCount.take st);cbn [Z.b2z];[|lia].
     destruct (proj2 (T eq_refl)) as [W|W];[lia|rewrite W in A;rewrite <-A;cbn;lia]. }
   assert (E:Z.b2z (r0 st && negb (flag st 168218))+Z.b2z (FaCount.drop st)=Z.b2z (r0 st)).
   { rewrite D. destruct (r0 st),(flag st 168218);cbn [andb negb Z.b2z] in *;try reflexivity.
     rewrite (proj2 (Z.eqb_neq (FaCount.size st) 0) ltac:(lia)). reflexivity. }
   pose proof (number (PtabCount.take st)). pose proof (number (r0 st)).
   unfold used in *. rewrite Z.mod_small;lia.
Qed.
Lemma occupancy d st : observed d st -> valid st -> used st<=15 ->
 FaCount.size st<=15 /\ IqCount.size st<=15.
Proof.
 intros H [A B] U. destruct (sizes _ _ H) as (F&I&P). pose proof (number (pending st)). lia.
Qed.
Theorem maintained init env s j : DutTrace.legal init env s (S j) -> valid (fst(s (S j))).
Proof.
 induction j as [|j IH];intro L.
 - pose proof (MatchPipeEdge.begin_reset _ _ _ _ L) as B.
   assert (A:pending (fst(s 1%nat))=false).
   { destruct (pending _) eqn:F;[|reflexivity].
     pose proof (proj1 (retained _ _ _ _ L F)). congruence. }
   unfold valid,used. destruct (PtabPipeline.capture _ _ _ _ L) as [C D].
   rewrite C,D,(FaCount.transition _ _ _ _ L),(proj1 (IqCountEdge.transition _ _ _ _ L)),
     (proj1 (PtabCountEdge.transition _ _ _ _ L)),B,A. split;reflexivity.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (PtabBound.maintained _ _ _ _ P) as U. specialize (IH P).
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   pose proof (flow _ _ _ _ L ltac:(lia)) as V. cbv zeta in V.
   destruct (PtabPipeline.capture _ _ _ _ L) as [C D].
   unfold valid,used. rewrite C,D,(FaCount.transition _ _ _ _ L),(proj1 (IqCountEdge.transition _ _ _ _ L)),
     (proj1 (PtabCountEdge.transition _ _ _ _ L)).
   set (st:=fst (s (S j))) in *.
   destruct (powered (env (S j))) eqn:Y.
   2: { assert (A:pending (fst(s (S(S j))))=false).
        { destruct (pending _) eqn:F;[|reflexivity].
          pose proof (proj1 (retained _ _ _ _ L F)). congruence. }
        rewrite A. split;reflexivity. }
   cbn [andb].
   destruct (occupancy _ _ H IH U) as [F I].
   pose proof (prediction d st H U (proj1 IH)) as E.
   rewrite (FaSafe.update _ _ H F).
   destruct (sizes _ _ H) as (NF&NI&NP).
   pose proof (FaSafe.bound _ _ H) as K. destruct IH as [Q R].
   pose proof (number (IqCount.push st)). pose proof (number (pending (fst(s (S(S j)))))).
   pose proof (number (IqCount.take st)).
   assert (T:IqCount.take st=true -> PtabCount.clear st=false /\ IqCount.size st<>0).
   { unfold IqCount.take. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq. change (IqCount.clear st) with (PtabCount.clear st). tauto. }
   unfold IqCount.count. change (IqCount.clear st) with (PtabCount.clear st).
   destruct (PtabCount.clear st).
   + destruct (IqCount.take st);[destruct (T eq_refl);discriminate|]. cbn [Z.b2z].
     rewrite Z.mod_small;lia.
   + specialize (K eq_refl). assert (Z.b2z (IqCount.take st)<=IqCount.size st).
     { destruct (IqCount.take st);cbn [Z.b2z];[destruct (T eq_refl);lia|lia]. }
     rewrite Z.mod_small;lia.
Qed.
Theorem capacity init env s j : DutTrace.legal init env s (S j) ->
 FaCount.size (fst(s (S j)))<=15 /\ IqCount.size (fst(s (S j)))<=15.
Proof.
 intro L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (occupancy _ _ H (maintained _ _ _ _ L) (PtabBound.maintained _ _ _ _ L)).
Qed.
End FrontBalance.
