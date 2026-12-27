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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutFrontOccupied HumaDutMatchDecodeBus HumaDutResetPropagate HumaDutResetEval HumaDutResetZero HumaDutExDivTrace HumaDutExDivZero.
From Huma Require Import HumaDutFrontValidPins HumaDutFrontValidMux.
Module FrontValid.
Import ExDivZero Unique ResetZero ResetEval ResetPropagate FrontValidPins MatchFront.
Lemma disconnected init env s j : DutTrace.legal init env s (S j) ->
 flag (env j) 2=false -> word (cycle s (S j)) 260569=0.
Proof.
 intros L D. destruct (ExDivTrace.timing _ _ _ _ L) as [d [H [U [_ R]]]].
 pose proof certified as C. unfold audit in C. apply andb_true_iff in C as [C F].
 apply andb_true_iff in C as [_ A]. pose proof (prepared locations) as P.
 assert (B:true=true -> ExDivTrace.rst env j=false) by (intro;exact D).
 pose proof (one _ _ _ _ _ _ H U P R B _ false 276434 (empty _) A) as V.
 exact (one _ _ _ _ _ _ H U P R (fun X:false=true=>ltac:(discriminate X))
   _ true 260569 (more _ _ _ (empty _) V) F).
Qed.
Lemma propagate init env s j :
 DutTrace.legal init env s (S (S j)) ->
 (flag (env j) 2=true -> (forall k,(0<k)%nat -> allocation env s j<>Sent k) ->
   word (cycle s (S j)) 260569=0) ->
 (forall k,(0<k)%nat -> allocation env s (S j)<>Sent k) ->
 word (cycle s (S j)) 108082=0 /\ word (cycle s (S (S j))) 260569=0.
Proof.
 intros L IH A. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (ExDivTrace.timing _ _ _ _ L) as [d [H [U [_ R]]]].
 pose proof certified as C. unfold audit in C. apply andb_true_iff in C as [C _].
 apply andb_true_iff in C as [C _]. apply andb_true_iff in C as [C F].
 apply andb_true_iff in C as [C Z]. apply andb_true_iff in C as [X Y]. pose proof (prepared locations) as Q.
 assert (B:false=true -> ExDivTrace.rst env (S j)=false) by discriminate.
 assert (V:valid (cycle s (S j)) stage).
 { cbn [allocation] in A. destruct (MatchHold.ready (cycle s (S j))) eqn:M.
   - apply (FrontValidMux.selecting _ _ H M).
     assert (T:~(flag (cycle s (S j)) 158769=true \/ FrontCount.size (cycle s (S j))<>0)).
     { intro W. destruct (FrontOccupied.sent _ _ _ _ P W) as [k [K E]]. exact (A k K E). }
     assert (J:flag (cycle s (S j)) 158769=false) by (apply not_true_is_false;intro Y0;exact (T (or_introl Y0))).
     assert (N:FrontCount.size (cycle s (S j))=0) by (destruct (Z.eq_dec (FrontCount.size (cycle s (S j))) 0) as [N|N];[exact N|exfalso;exact (T (or_intror N))]).
     exact (sweep _ _ _ _ _ _ H U Q R B fresh _ (more _ _ _ (empty _)
       (FrontValidMux.raw_zero _ _ H J N)) X).
   - assert (K:word (cycle s (S j)) 260569=0).
     { destruct (flag (env j) 2) eqn:D;[exact (IH eq_refl A)|exact (disconnected _ _ _ _ P D)]. }
     pose proof (PhysicalPc.get _ _ H 158741 1 57 316 ltac:(vm_compute;auto)) as [W _].
     change (0<=word (cycle s (S j)) 158741<2) in W. unfold MatchHold.ready,flag in M.
     apply Z.eqb_neq in M. assert (J:word (cycle s (S j)) 158741=0) by (clear -W M;lia).
     pose proof (more _ _ _ (more _ _ _ (empty _) J) K) as D.
     pose proof (sweep _ _ _ _ _ _ H U Q R B lanes _ D Y) as T.
     unfold lanes in T. cbn [fold_left] in T.
     pose proof (more _ _ _ (empty _) (T 173516 eq_refl)) as S1.
     pose proof (more _ _ _ S1 (T 173526 eq_refl)) as S2.
     pose proof (more _ _ _ S2 (T 173537 eq_refl)) as S3.
     pose proof (more _ _ _ S3 (T 173547 eq_refl)) as S4.
     pose proof (more _ _ _ S4 (T 173558 eq_refl)) as S5.
     pose proof (more _ _ _ S5 (T 173568 eq_refl)) as S6.
     pose proof (more _ _ _ S6 (T 173579 eq_refl)) as S7.
     pose proof (more _ _ _ S7 (T 173589 eq_refl)) as S8.
     exact S8. }
 pose proof (sweep _ _ _ _ _ _ H U Q R B outs _ V Z) as G.
 split;[exact (G 108082 eq_refl)|exact (one _ _ _ _ _ _ H U Q R B _ true 260569 G F)].
Qed.
End FrontValid.
