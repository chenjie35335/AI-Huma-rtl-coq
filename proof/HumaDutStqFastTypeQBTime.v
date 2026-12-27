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
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBClear
 HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge.
Module StqFastTypeQBTime.
Import StqFastTypeQBStageBits StqFastTypeQBClear StqFastTypeQBDispatch MatchPipeEdge.
Definition quiet (s:nat->IFF) k t j :=
 forall u,(t<=u<j)%nat -> cleared (fst (s u)) k=false.
Definition carried s k i j (o:origin) :=
 exists t, o=Some t /\ (t<j)%nat /\ ticket (fst (s t)) i k=true /\ quiet s k t j.
Lemma none s k i j : ~ carried s k i j None.
Proof. intros [t [E _]]. discriminate. Qed.
Lemma next s k i j o :
 carried s k i j o /\ cleared (fst (s j)) k=false -> carried s k i (S j) o.
Proof.
 intros [[t [A [B [C D]]]] E]. exists t. repeat split;try assumption;try lia.
 intros u U. destruct (Nat.eq_dec u j);[subst;assumption|apply D;lia].
Qed.
Lemma advance s k i j o : (forall t,o=Some t -> (t<j)%nat) ->
 (carried s k i j o /\ cleared (fst (s j)) k=false <-> carried s k i (S j) o).
Proof.
 intro H. split;[apply next|]. intros [t [A [B [C D]]]]. specialize (H _ A).
 split;[exists t;repeat split;try assumption;intros u U|];apply D;lia.
Qed.
Lemma decode_bound env s j : forall t,decode_time env s j=Some t -> (t<j)%nat.
Proof.
 induction j;intros t E;cbn [decode_time] in E;[discriminate|].
 destruct (powered (env j));[|discriminate].
 destruct (take_decode _);[inversion E;lia|specialize (IHj _ E);lia].
Qed.
Lemma rename_bound env s j : forall t,rename_time env s j=Some t -> (t<j)%nat.
Proof.
 induction j;intros t E;cbn [rename_time] in E;[discriminate|].
 destruct (powered (env j));[|discriminate].
 destruct (take_rename _);[pose proof (decode_bound _ _ _ _ E)|specialize (IHj _ E)];lia.
Qed.
Lemma decoded start env s j i k : DutTrace.legal start env s (S j) ->
 (i<8)%nat -> 0<=k<32 ->
 (dec (fst (s (S j))) i k=true <-> carried s k i (S j) (decode_time env s (S j))).
Proof.
 intros L I K. induction j as [|j IH];rewrite (StqFastTypeQBEdge.decode _ _ _ _ _ _ L I K);
  cbn [decode_time];unfold at_cycle.
 - rewrite (begin_reset _ _ _ _ L). split;[discriminate|intro E;exact (False_rect _ (none _ _ _ _ E))].
 - destruct (powered _);[|split;[discriminate|intro E;exact (False_rect _ (none _ _ _ _ E))]].
   rewrite andb_true_iff,negb_true_iff. destruct (take_decode _).
   + split.
     * intros [A B]. exists (S j). repeat split;try assumption;try lia. intros u U.
       replace u with (S j) by lia. assumption.
     * intros [t [A [B [C D]]]]. inversion A;subst. split;[assumption|apply D;lia].
   + rewrite (IH (DutEdge.previous _ _ _ _ L)). apply (advance _ _ _ _ _ (decode_bound env s (S j))).
Qed.
Lemma renamed start env s j i k : DutTrace.legal start env s (S j) ->
 (i<8)%nat -> 0<=k<32 ->
 (dep (fst (s (S j))) i k=true <-> carried s k i (S j) (rename_time env s (S j))).
Proof.
 intros L I K. induction j as [|j IH];rewrite (StqFastTypeQBEdge.rename _ _ _ _ _ _ L I K);
  cbn [rename_time];unfold at_cycle.
 - rewrite (begin_reset _ _ _ _ L). split;[discriminate|intro E;exact (False_rect _ (none _ _ _ _ E))].
 - destruct (powered _);[|split;[discriminate|intro E;exact (False_rect _ (none _ _ _ _ E))]].
   rewrite andb_true_iff,negb_true_iff. destruct (take_rename _).
   + rewrite (decoded _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I K). apply (advance _ _ _ _ _ (decode_bound env s (S j))).
   + rewrite (IH (DutEdge.previous _ _ _ _ L)). apply (advance _ _ _ _ _ (rename_bound env s (S j))).
Qed.
End StqFastTypeQBTime.
