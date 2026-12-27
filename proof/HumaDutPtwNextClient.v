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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
Module PtwClient.
Definition unused (q:link) := input_at (id q) (page q) (idx q).
Definition unknown n := L n 10 (Z.to_nat (n - 385086)).
Definition ctl off := tap_expr 1 (Tap 328458 2 (Some off) 817 812).
Record row := Client {
  channel:Z; regs:bank; cancel:link; free:link;
  discard:link; hide:link; x1:link; skip1:link; x2:link;
  phase1:link; x3:link; reset1:link; x4:link;
  publish_mux:link; skip2:link; x5:link; phase2:link; x6:link; reset2:link; x7:link
}.
Definition hidden q c x b := drives q 130 (VExprCond c (op x) (op b)) /\ unused x.
Definition enabled q c a x := drives q 130 (VExprCond c (op a) (op x)) /\ unused x.
Definition zeroed q c t := drives q 130 (VExprCond (op c) (RV.lit 130 0) (op t)).
Definition wired c :=
  let b:=regs c in circuit b 130 /\ atwidth (cancel c) 1 /\ atwidth (free c) 1 /\
  proper 1 (Tap 328458 2 (Some (channel c)) 817 812) /\
  zeroed (discard c) (free c) (flop b) /\
  hidden (hide c) (ctl (channel c)) (x1 c) (discard c) /\
  hidden (skip1 c) (op (cancel c)) (x2 c) (hide c) /\
  enabled (phase1 c) (RV.lit 1 1) (skip1 c) (x3 c) /\
  enabled (reset1 c) (node 2) (phase1 c) (x4 c) /\
  drives (publish_mux c) 130 (VExprCond (ctl (channel c)) (node 199987) (op (reset1 c))) /\
  hidden (skip2 c) (op (cancel c)) (x5 c) (publish_mux c) /\
  enabled (phase2 c) (RV.lit 1 1) (skip2 c) (x6 c) /\
  enabled (reset2 c) (node 2) (phase2 c) (x7 c) /\
  zeroed (src b) (cancel c) (reset2 c).

Definition i_bank := Bank (L 232810 846 844) (L 340983 820 344) (L 340982 820 193)
  (unknown 386481) (L 340981 820 42) (L 340980 819 866) (L 340977 819 563)
  (L 340978 819 715) (unknown 386480) (unknown 386479).
Definition d_bank := Bank (L 232809 846 843) (L 341000 820 345) (L 340999 820 194)
  (unknown 386493) (L 340997 820 43) (L 340996 819 867) (L 340994 819 564)
  (L 340995 819 716) (unknown 386491) (unknown 386490).
Definition itlb := Client 1 i_bank (L 160127 96 136) (L 109502 400 27)
  (L 340967 403 404) (L 340969 817 975) (unknown 386472) (L 340970 818 153) (unknown 386473)
  (L 340971 818 446) (unknown 386474) (L 340972 818 760) (unknown 386475)
  (L 340973 818 932) (L 340974 819 110) (unknown 386476)
  (L 340975 819 261) (unknown 386477) (L 340976 819 412) (unknown 386478).
Definition dtlb := Client 0 d_bank (L 94050 302 529) (L 72770 807 271)
  (L 340984 807 291) (L 340985 817 976) (unknown 386482) (L 340986 818 154) (unknown 386483)
  (L 340988 818 447) (unknown 386485) (L 340989 818 761) (unknown 386486)
  (L 340990 818 933) (L 340991 819 111) (unknown 386487)
  (L 340992 819 262) (unknown 386488) (L 340993 819 413) (unknown 386489).
Lemma circuits : wired dtlb /\ wired itlb.
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PtwClient.
