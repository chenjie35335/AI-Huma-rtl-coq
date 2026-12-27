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
Module MemReadyLoad.
Definition pos i := (2*i+1)%nat.
Definition report (i:nat) := nth i [
  (Pin 177054 250 248);
  (Pin 177066 250 265);
  (Pin 177078 250 282);
  (Pin 177088 250 299);
  (Pin 177100 250 316);
  (Pin 177111 250 333);
  (Pin 177122 250 350);
  (Pin 177134 250 367)] ((Pin 177054 250 248)).
Definition cmp (i:nat) := nth i [
  (Pin 177059 251 107);
  (Pin 177070 251 136);
  (Pin 177082 251 165);
  (Pin 177093 251 194);
  (Pin 177104 251 223);
  (Pin 177115 251 252);
  (Pin 177126 251 281);
  (Pin 177139 251 310)] ((Pin 177059 251 107)).
Definition cert i :=
  at_pin (report i) 104 /\
  id (MemReady.valid (header_of (pos i))) = key (LdEnable.enable i) /\
  drives (cmp i) 1 (VExprBinOp VBinEq (tap_expr 1 (sel (report i) 104 102))
    (tap_expr 1 (sel (rob i) 147 26))) /\
  drives (pred (header_of (pos i))) 1 (VExprBinOp VBinLAnd
    (tap_expr 1 (sel (report i) 104 103)) (ref (cmp i))).
Lemma checked i : (i<8)%nat -> cert i.
Proof. do 8 (destruct i;[intros;vm_compute;repeat constructor;discriminate|]). lia. Qed.
Lemma report_key st i : (i<8)%nat -> word st (id (report i))=LdTrace.report st i.
Proof. do 8 (destruct i;[intros;reflexivity|]). lia. Qed.
Definition recorded st q delta := word st (ExLoadRob.base q+delta) mod 2^1.
Definition ready st i :=
  let q:=ExLoadRetire.robno st i in
  recorded st q 3=1 /\ recorded st q 1=rob_flag st i.
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st:=fst (snapshots j) in
  DutTrace.guarded st (port (pos i)) <->
  (rst st=true -> LdEnable.valid st i=true -> ready st i).
Proof.
  intros L I st. destruct (ContGate.context _ _ _ _ L) as [d [H [R _]]]. fold st in H,R.
  destruct (checked i I) as [T [U [A K]]].
  pose proof (MemReady.slice _ _ H _ _ 102 1 T ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as X.
  pose proof (MemReady.equal _ _ H _ _ _ _ _ _ A X (proj1 (rob_read _ _ H i I))) as F.
  destruct (MemReady.slice _ _ H _ _ 103 1 T ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [B J].
  set (x:=bitSlice (word st (id (report i))) 103 (103+1)) in *.
  assert (Y: x=Z.b2z (x=?1)).
  { change (0<=x<2) in B. assert (x=0 \/ x=1) as [->| ->] by lia;reflexivity. }
  rewrite Y in J.
  pose proof (MemReady.both _ _ H _ _ _ _ _ K J F) as M.
  rewrite (header_value _ _ H (pos i) _ ltac:(unfold pos;lia) R M),U,
    (LdEnable.decoded _ _ H i (LdTrace.verified _ I)),andb_true_iff,!Z.eqb_eq.
  destruct (ExLoadRetire.on_trace _ _ _ _ _ L I) as [Q V]. fold st in Q,V.
  pose proof (ExLoadRob.fields _ Q) as D. unfold ExLoadRob.layout in D.
  rewrite !andb_true_iff in D. destruct D as [[_ Flag] Seen].
  unfold x,ready,recorded. rewrite (report_key st i I),V.
  rewrite (ExLoadRob.field_value st _ _ _ _ 1 Q Flag ltac:(lia) ltac:(lia)),
          (ExLoadRob.field_value st _ _ _ _ 1 Q Seen ltac:(lia) ltac:(lia)).
  destruct (LdEnable.valid st i);[tauto|]. split;intros _ _ E;discriminate.
Qed.
End MemReadyLoad.
