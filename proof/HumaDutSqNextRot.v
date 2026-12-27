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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextMetadata.
Import SqNextRoutes.
From Huma Require Import HumaDutSqNextFold HumaDutSqNextCert.
Import SqNextFold.
Module SqNextRot.
Definition line st b l := Z.testbit (word st (control b)) (Z.of_nat l).
Definition col st i b := Z.testbit (word st 260313) (Z.of_nat ((b+8-i) mod 8)).
Definition bankout st b := mix (entry st b) (line st b) 16.
Lemma positions b : (b<8)%nat -> located 8 (997+b) (control b) 16.
Proof.
 intro B. assert (K:fold_right (fun n P => located 8 (997+n) (control n) 16 /\ P) True (seq 0 8)).
 { vm_compute. repeat constructor. }
 cbn [seq fold_right] in K.
 destruct b as [|[|[|[|[|[|[|[|b]]]]]]]];try lia;tauto.
Qed.
Lemma head_pos : located 865 1254 260313 8.
Proof. vm_compute. auto. Qed.
Section Net.
Variables d st : State.
Hypothesis H : observed d st.
Lemma row_bit b l : (b<8)%nat -> (l<16)%nat ->
 ev d st (tap_expr 1 (rowtap b l)) = value 1 (Z.b2z (line st b l)).
Proof.
 intros B L. rewrite (RobFlags.bit_at d st H).
 - unfold line,rowtap,pick. cbn [key offset]. now rewrite Reclaim.extract by lia.
 - split;[exact (positions _ B)|]. cbn [rowtap offset Bus.size]. lia.
Qed.
Lemma col_bit i b :
 ev d st (tap_expr 1 (coltap i b)) = value 1 (Z.b2z (col st i b)).
Proof.
 rewrite (RobFlags.bit_at d st H).
 - unfold col,coltap,pick. cbn [key offset]. now rewrite Reclaim.extract by lia.
 - split;[exact head_pos|]. cbn [coltap offset Bus.size].
   pose proof (Nat.mod_upper_bound (b+8-i) 8 ltac:(lia)). lia.
Qed.
Lemma bank_read b : (b<8)%nat -> good d st 147 (data b) (bankout st b).
Proof.
 intro B. destruct (SqNextCert.valid _ B) as [A _].
 apply (fold_rows d st H _ _ _ _ _ _ A).
 - intros l L. exact (SqNextEntries.evaluate d st _ H (SqNextEntries.valid b l B ltac:(lia))).
 - intros l L. apply row_bit;lia.
Qed.
Theorem read i : (i<8)%nat -> word st (Dest.row i) = mix (bankout st) (col st i) 8.
Proof.
 intro I. destruct (SqNextCert.valid _ I) as [_ [A R]].
 pose proof (fold_rows d st H _ _ _ _ (bankout st) (col st i) A
  (fun j J => bank_read j ltac:(lia)) (fun j J => col_bit i j)) as [_ V].
 rewrite <- R. destruct A as [_ [P _]]. exact (Stq.result _ _ H _ _ _ _ P V).
Qed.
End Net.
Lemma unique xs flags n k : (k<n)%nat ->
 (forall j, (j<n)%nat -> flags j = Nat.eqb j k) -> mix xs flags n = xs k.
Proof.
 intros K T. unfold mix. assert (L:In k (seq 0 n)) by (apply in_seq;lia).
 assert (U:forall j,In j (seq 0 n) -> flags j = Nat.eqb j k).
 { intros j J. apply T. apply in_seq in J. lia. }
 pose proof (seq_NoDup n 0) as D. clear K T.
 revert U L D. generalize (seq 0 n). intros ns U L D.
 apply in_split in L. destruct L as [a [b E]]. subst ns.
 induction a as [|x a IH];cbn [app map fold_right].
 - rewrite (U k (or_introl eq_refl)),Nat.eqb_refl. inversion D;subst.
   assert (V:forall j, In j b -> flags j = false).
   { intros j J. rewrite U by now right. apply Nat.eqb_neq. intros ->. contradiction. }
   assert (W:map (fun a => if flags a then xs a else 0) b = map (fun _ => 0) b).
   { apply map_ext_in. intros j J. now rewrite (V j J). }
   rewrite W. clear -b. induction b;cbn [map fold_right];[apply Z.lor_0_r|].
   now rewrite Z.lor_0_l.
 - inversion D;subst. assert (N:x<>k) by (intro E;subst;apply H1;apply in_or_app;right;now left).
   rewrite U by now left. rewrite (proj2 (Nat.eqb_neq _ _) N),Z.lor_0_l.
   apply IH;[intros;apply U;now right|assumption].
Qed.
Theorem selected d st i b l : observed d st -> (i<8)%nat -> (b<8)%nat -> (l<16)%nat ->
 (forall j,(j<8)%nat -> col st i j = Nat.eqb j b) ->
 (forall j,(j<16)%nat -> line st b j = Nat.eqb j l) ->
 word st (Dest.row i) = entry st b l.
Proof.
 intros H I B L X Y. rewrite (read _ _ H i I),(unique _ _ _ _ B X).
 apply unique;assumption.
Qed.
End SqNextRot.
