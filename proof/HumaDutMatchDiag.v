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
From Huma Require Import HumaDutMatchFtqPorts HumaDutMatchFtqRead HumaDutMatchFtq
  HumaDutMatchFtqView HumaDutMatchPort HumaDutStqPack HumaDutStq HumaDutMatchFtqLogic.
Import MatchFtqPorts MatchFtqRead.
Module MatchDiag.
Record ports := Ports { en:link; live:link; aligned:link; same_line:link; fault:link; va:link; pc:link }.
Definition rows := [
  Ports (L 328900 302 834) (L 177219 251 111) (L 177220 268 65) (L 177221 266 61) (L 177222 251 112) (L 177204 251 108) (L 130260 267 632);
  Ports (L 359897 302 842) (L 177235 251 140) (L 177236 268 72) (L 177237 266 74) (L 177238 251 141) (L 177223 251 137) (L 130379 267 640);
  Ports (L 359895 302 841) (L 177251 251 169) (L 177252 268 79) (L 177253 266 87) (L 177254 251 170) (L 177239 251 166) (L 130488 267 648);
  Ports (L 359892 302 840) (L 177270 251 198) (L 177271 268 86) (L 177272 266 100) (L 177273 251 199) (L 177255 251 195) (L 130648 267 656);
  Ports (L 359890 302 839) (L 177288 251 227) (L 177289 268 93) (L 177290 266 113) (L 177292 251 228) (L 177275 251 224) (L 130764 267 664);
  Ports (L 359888 302 838) (L 177307 251 256) (L 177308 268 100) (L 177310 266 126) (L 177311 251 257) (L 177293 251 253) (L 130857 267 672);
  Ports (L 359886 302 837) (L 177324 251 285) (L 177325 268 107) (L 177326 266 139) (L 177327 251 286) (L 177312 251 282) (L 131016 267 680);
  Ports (L 359884 302 836) (L 177341 251 314) (L 177342 268 114) (L 177343 266 152) (L 177344 251 315) (L 177328 251 311) (L 131167 267 688)].
Definition zero := L 0 0 0.
Definition row i := nth i rows (Ports zero zero zero zero zero zero zero).
Definition gate i := Tap 173650 8 (Some (Z.of_nat i)) 298 1056.
Definition field i o := Tap (id (result (at_slot i))) 447 (Some o) 250 (249+17*i).
Definition bad i := Tap (Dest.row i) 147 (Some 15) 217 (42+i).
Definition top i := Tap (id (va (row i))) 32 (Some 6) 251 (108+29*i).
Definition idx i := tap_expr 3 (FetchLine.off i).
Definition increment i := join 32 5 (RV.lit 27 0) (join 5 2 (idx i) (RV.lit 2 0)).
Definition report i n := nth (80+4*i+n) assert_ports (0,0).
Definition output_pair i n z :=
  let k := (160+8*i+2*n)%nat in
  row_at outputs 0 k = Some (eqn (fst (report i n)) (op (en (row i)))) /\
  row_at outputs 0 (S k) = Some (eqn (snd (report i n)) (op z)).
Definition certified i :=
  let r := row i in
  proper 1 (gate i) /\ proper 8 (field i 386) /\ proper 1 (field i 394) /\
  proper 32 (field i 415) /\ proper 26 (field i 421) /\ proper 1 (bad i) /\
  proper 26 (top i) /\ located (ReadZero.page (pc r)) (ReadZero.idx (pc r)) (id (pc r)) 32 /\
  drives (en r) 1 (VExprCond (tap_expr 1 (gate i)) (RV.lit 1 1) (RV.lit 1 0)) /\
  drives (live r) 1 (VExprBinOp VBinShr (tap_expr 8 (field i 386)) (VExprBinOp VBinMul (idx i) (RV.num 1))) /\
  drives (va r) 32 (VExprBinOp VBinAdd (tap_expr 32 (field i 415)) (increment i)) /\
  drives (aligned r) 1 (VExprBinOp VBinEq (op (va r)) (op (pc r))) /\
  drives (same_line r) 1 (VExprBinOp VBinEq (tap_expr 26 (top i)) (tap_expr 26 (field i 421))) /\
  drives (fault r) 1 (VExprBinOp VBinEq (tap_expr 1 (field i 394)) (tap_expr 1 (bad i))) /\
  output_pair i 0 (live r) /\ output_pair i 1 (aligned r) /\ output_pair i 2 (same_line r) /\ output_pair i 3 (fault r).
Lemma cert i : (i<8)%nat -> certified i.
Proof. intro I. do 8 (destruct i; [vm_compute;repeat constructor;discriminate|]);lia. Qed.
End MatchDiag.
