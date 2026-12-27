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
Module ContSame.
Definition enable_pin i := nth i [359897;359895;359892;359890;359888;359886;359884] 0.
Definition compare_pin i := nth i [173763;173765;173767;173769;173773;173775;173778] 0.
Definition valid_pin i := nth i [173764;173766;173768;173772;173774;173776;173779] 0.
Definition compare_row i := nth i [194;197;199;201;203;205;207]%nat O.
Definition valid_row i := nth i [244;246;247;248;249;250;251]%nat O.
Definition pin i := 364030 + 2 * Z.of_nat i.
Definition cert i :=
  nth (73+i) assert_ports (0,0) = (pin i, pin i+1) /\
  row_at cells 302 (842-i) = Some (eqn (enable_pin i)
    (VExprCond (tap_expr 1 (lane (S i))) (RV.lit 1 1) (RV.lit 1 0))) /\
  row_at cells 306 (513-i) = Some (eqn (enable_pin i+1)
    (VExprCond (node 2) (node (enable_pin i)) (RV.lit 1 0))) /\
  row_at outputs 0 (146+2*i) = Some (eqn (pin i) (node (enable_pin i+1))) /\
  row_at cells 386 (compare_row i) = Some (eqn (compare_pin i)
    (VExprBinOp VBinEq (node (key (Npc.ftq (S i)))) (node (key (Npc.npc i))))) /\
  row_at cells 388 (valid_row i) = Some (eqn (valid_pin i)
    (VExprBinOp VBinLAnd (tap_expr 1 (lane i)) (node (compare_pin i)))) /\
  row_at outputs 0 (147+2*i) = Some (eqn (pin i+1) (node (valid_pin i))).
Lemma certified i : (i<7)%nat -> cert i.
Proof. do 7 (destruct i; [intros;vm_compute;repeat constructor;reflexivity|]). lia. Qed.

(* Later retirement excludes every flush path and entails earlier
   validity. No next cycle, reset extension or selector choice is needed. *)
Lemma no_flush d st i :
  observed d st -> (i<7)%nat -> active st (S i) = true -> word st 89879 = 0.
Proof.
  intros H I V. destruct (Z.eq_dec (word st 89879) 0) as [E|F]; [exact E|].
  unfold active,EdgeRetire.rob_valid in V. rewrite (NpcRob.flush_mask _ _ H F) in V.
  do 7 (destruct i;[discriminate|]). lia.
Qed.
Definition local_target st i := if Npc.ctl st i then Npc.target st i else Npc.advance st i.
Definition transition st i :=
  rst st = true -> active st (S i) = true -> cur st (S i) = local_target st i.

Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<7)%nat ->
  let st := fst (snapshots j) in
  diagnostic st (73+i) <-> transition st i.
Proof.
  intros L I st. destruct (ContGate.context _ _ _ _ L) as [d [H [R _]]]. fold st in H,R.
  destruct (certified i I) as [P [A [K [G [T [W V]]]]]].
  destruct (NpcCert.certified (S i) ltac:(lia)) as [_ [_ [FT _]]].
  destruct (NpcCert.certified i ltac:(lia)) as [_ [_ [_ [NP _]]]].
  pose proof (guard _ _ H R _ _ _ _ _ _ _ _ _ _ A K G
    (slot _ _ H (S i) ltac:(lia))) as EN.
  pose proof (equal _ _ H _ _ _ _ _ _ _ _ _ T FT NP) as C.
  pose proof (both _ _ H _ _ _ _ _ _ _ W (slot _ _ H i ltac:(lia)) C) as B.
  pose proof (port_bit _ _ H _ _ _ _ V B) as OK.
  unfold diagnostic. rewrite P. unfold DutTrace.guarded. cbn [fst snd].
  rewrite EN,OK, !andb_true_iff, Z.eqb_eq, !(ContGate.live d st H R), !andb_true_iff.
  rewrite <- (proj1 (NpcCert.table st (S i) ltac:(lia))), <- (proj2 (NpcCert.table st i ltac:(lia))).
  pose proof (NpcTrace.on_trace _ _ _ _ i L ltac:(lia)) as N. fold st in N. rewrite N.
  unfold transition,cur,local_target,Npc.result,PhysicalPc.branch.
  split.
  - intros D X Y. rewrite (no_flush d st i H I Y) in D. exact (proj2 (D (conj X (conj X Y)))).
  - intros D [X [_ Y]]. split.
    + split; [exact X|]. unfold active in *. apply Z.eqb_eq.
      apply (ContPrefix.preceding _ _ H (S i) i ltac:(lia) ltac:(lia)). now apply Z.eqb_eq.
    + rewrite (no_flush d st i H I Y). exact (D X Y).
Qed.
End ContSame.
