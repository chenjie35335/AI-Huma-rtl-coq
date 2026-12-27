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
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqRead HumaDutStqArray
  HumaDutSqWbd HumaDutSqPrefix HumaDutExLoadRob HumaDutExLoadRetire.
Import Stq.
From Huma Require Import HumaDutMemReady.
Import MemReady.
From Huma Require Import HumaDutMemReadyStore.
Import StqTrace MemReadyStore.
Module MemReadyQueue.
Import StqArray.
Definition layout q :=
  field_at q 165 21 1 && field_at q 164 11 1 && field_at q 163 3 1 &&
  field_at q 155 23 1 && field_at q 162 13 1 && field_at q 154 1 1 &&
  field_at q 151 5 1 && field_at q 38 15 7 && field_at q 37 14 1.
Lemma all_fields : forallb (fun n => layout (Z.of_nat n)) (seq 0 64) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque array.
Lemma fields q : 0 <= q < 64 -> layout q = true.
Proof.
  intro B. pose proof (proj1 (forallb_forall _ _) all_fields (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as X.
  cbv beta in X. now rewrite Z2Nat.id in X by lia.
Qed.
Definition required st i :=
  let q:=qid st i in
  live st q && (ff st q 21 1 =? 1) && (ff st q 11 1 =? 1) && (ff st q 3 1 =? 1)
    && SqWbd.wbd st q && negb (ff st q 13 1 =? 1) && negb (ff st q 1 1 =? 1)
    && negb (ff st q 5 1 =? 1) && (ff st q 15 7 =? ExLoadRetire.robno st i)
    && (ff st q 14 1 =? rob_flag st i).
Lemma selected start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st:=fst (snapshots j) in ready_bits st i = required st i.
Proof.
  intros L I st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (StqRead.read _ _ H U _ _ (StqTrace.cert i I)) as [B R].
  fold st in B,R. fold (qid st i) in B,R.
  pose proof (fields _ B) as T. unfold layout in T. rewrite !andb_true_iff in T.
  destruct T as [[[[[[[[VA PA] D] W] F] C] X] ID] FL].
  unfold ready_bits,required,flagbit,ent,path,SqWbd.wbd,ff.
  cbv [pick Stq.field offset key]. rewrite R.
  rewrite (field_value st _ _ _ _ 1 B VA ltac:(lia) ltac:(lia)),
          (field_value st _ _ _ _ 1 B PA ltac:(lia) ltac:(lia)),
          (field_value st _ _ _ _ 1 B D ltac:(lia) ltac:(lia)),
          (field_value st _ _ _ _ 1 B W ltac:(lia) ltac:(lia)),
          (field_value st _ _ _ _ 1 B F ltac:(lia) ltac:(lia)),
          (field_value st _ _ _ _ 1 B C ltac:(lia) ltac:(lia)),
          (field_value st _ _ _ _ 1 B X ltac:(lia) ltac:(lia)),
          (field_value st _ _ _ _ 7 B ID ltac:(lia) ltac:(lia)),
          (field_value st _ _ _ _ 1 B FL ltac:(lia) ltac:(lia)).
  reflexivity.
Qed.
Definition ready st i :=
  let q:=qid st i in
  live st q=true /\ ff st q 21 1=1 /\ ff st q 11 1=1 /\ ff st q 3 1=1 /\
  ff st q 13 1=0 /\ ff st q 1 1=0 /\ ff st q 5 1=0 /\
  ff st q 15 7=ExLoadRetire.robno st i /\ ff st q 14 1=rob_flag st i.
Lemma zero st q delta : negb (ff st q delta 1 =? 1)=true <-> ff st q delta 1=0.
Proof.
  assert (0<=ff st q delta 1<2) by (unfold ff;apply Z.mod_pos_bound;lia).
  rewrite negb_true_iff,Z.eqb_neq. lia.
Qed.
Lemma reduced st i :
  SqWbd.wbd st (qid st i)=true ->
  (required st i=true <-> ready st i).
Proof.
  intro W. unfold required,ready. rewrite W,andb_true_r,!andb_true_iff,!zero,!Z.eqb_eq. tauto.
Qed.
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st:=fst (snapshots j) in
  DutTrace.guarded st (MemReady.port (pos i)) <->
  (rst st=true -> StqProtocol.committing st i=true -> StqProtocol.permitted st i=true -> ready st i).
Proof.
  intros L I st. destruct (ContGate.context _ _ _ _ L) as [d [H [R _]]]. fold st in H,R.
  rewrite (header_value _ _ H (pos i) _ ltac:(unfold pos;lia) R (MemReadyStore.check _ _ H i I)),(MemReadyStore.enabled _ _ I).
  pose proof (selected _ _ _ _ _ L I) as S. fold st in S. rewrite S.
  assert (W: prior st i st_en st_en_in=1 -> SqWbd.wbd st (qid st i)=true).
  { intro A. exact (proj1 (proj2 (proj1 (SqPrefix.enabled _ _ _ _ _ L I) A))). }
  assert (V:prior st i st_en st_en_in=1 <-> StqProtocol.committing st i=true /\ StqProtocol.permitted st i=true).
  { destruct (StqTrace.on_trace _ _ _ _ _ L I) as [_ [E _]].
    pose proof (StqProtocol.decoded _ _ _ _ _ L I) as F. fold st in E,F. rewrite E,F,<- andb_true_iff.
    destruct (_ && _)%bool; split;intros;try reflexivity;discriminate. }
  split.
  - intros X B C D. pose proof (proj2 V (conj C D)) as A.
    exact (proj1 (reduced _ _ (W A)) (X B A)).
  - intros X B A. destruct (proj1 V A) as [C D]. exact (proj2 (reduced _ _ (W A)) (X B C D)).
Qed.
End MemReadyQueue.
