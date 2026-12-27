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
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutPtwNextPayload HumaDutMatchFtqLogic.
From Huma Require HumaWalkPte HumaPtw.
Import PtwPayload.
From Huma Require Import HumaDutPtwNextResult.
From Huma Require HumaPtwAccess.
From Huma Require Import HumaDutPtwNextAccess.
Import PtwAccess.
From Coq Require Import btauto.Btauto.
From Huma Require Import HumaDutPtwNextData HumaDutPtwNextDPaths HumaDutStqWrite.
Module PipelineDataPermPins.
Import PtwData.
Record pins:=Pin { code:link; yes:link; denied:link; pre:link; dn:link; y:link; na:link; x:link; sf:link;
 reject:link; uf:link; usr:link; nu:link; su:link; md:link; xl:link; nr:link; nm:link; m:link }.
Definition lane i:=nth i [
Pin (L 90574 787 744) (L 90518 787 659) (L 90517 787 549) (L 90517 787 549) (L 90517 787 549) (L 90515 787 463) (L 90516 787 165) (L 90512 787 346) (L 90514 787 193) (L 90508 787 215) (L 90511 787 192) (L 93935 32 434) (L 90510 787 163) (L 90513 787 164) (L 93939 32 435) (L 90504 787 145) (L 90505 787 161) (L 90507 787 191) (L 90506 787 162);
  Pin (L 91122 787 756) (L 91065 787 691) (L 91064 787 605) (L 91064 787 605) (L 91064 787 605) (L 91062 787 493) (L 91063 787 175) (L 91059 787 404) (L 91061 787 201) (L 91055 787 275) (L 91058 787 200) (L 93935 32 434) (L 91057 787 173) (L 91060 787 174) (L 93939 32 435) (L 91051 787 151) (L 91052 787 171) (L 91054 787 199) (L 91053 787 172);
  Pin (L 91663 787 758) (L 91610 787 714) (L 91609 787 628) (L 91609 787 628) (L 91609 787 628) (L 91607 787 516) (L 91608 787 181) (L 91604 787 427) (L 91606 787 205) (L 91601 787 298) (L 91603 787 204) (L 93935 32 434) (L 91602 787 179) (L 91605 787 180) (L 93939 32 435) (L 91597 787 152) (L 91598 787 177) (L 91600 787 203) (L 91599 787 178);
  Pin (L 92192 789 244) (L 92139 788 203) (L 92137 788 20) (L 92137 788 20) (L 92137 788 20) (L 92135 787 919) (L 92136 787 778) (L 92132 787 872) (L 92134 787 804) (L 92129 787 827) (L 92131 787 803) (L 93935 32 434) (L 92130 787 776) (L 92133 787 777) (L 93939 32 435) (L 92125 787 750) (L 92126 787 774) (L 92128 787 802) (L 92127 787 775);
  Pin (L 92738 797 886) (L 92681 797 777) (L 92680 797 671) (L 92677 797 627) (L 92678 796 210) (L 92675 797 456) (L 92676 796 209) (L 92672 797 157) (L 92674 796 617) (L 92669 796 206) (L 92671 796 616) (L 93935 32 434) (L 92670 796 207) (L 92673 796 208) (L 93939 32 435) (L 92667 795 467) (L 92669 796 206) (L 92669 796 206) (L 92669 796 206);
  Pin (L 93273 804 166) (L 93221 804 56) (L 93220 803 703) (L 93218 803 593) (L 93219 802 407) (L 93216 803 421) (L 93217 802 406) (L 93213 803 248) (L 93215 803 29) (L 93210 802 403) (L 93212 803 28) (L 93935 32 434) (L 93211 802 404) (L 93214 802 405) (L 93939 32 435) (L 93208 802 376) (L 93210 802 403) (L 93210 802 403) (L 93210 802 403);
  Pin (L 94010 807 155) (L 93947 807 111) (L 93946 807 70) (L 93944 807 29) (L 93945 806 677) (L 93942 806 835) (L 93943 806 676) (L 93938 806 791) (L 93941 806 703) (L 93934 806 673) (L 93937 806 702) (L 93935 32 434) (L 93936 806 674) (L 93940 806 675) (L 93939 32 435) (L 93932 806 648) (L 93934 806 673) (L 93934 806 673) (L 93934 806 673)] (Pin (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) ).
Definition attr r j:=tap_expr 1 (ReadZero.t (xl r) 29 j).
Definition route r (wr:bool):=
 drives (code r) 2 (VExprCond (op(yes r)) (RV.lit 2 1) (RV.lit 2 2)) /\
 drives (yes r) 1 (inv (op(denied r))) /\
 (if wr then drives (denied r) 1 (or2 (op(pre r)) (op(dn r))) /\ drives (dn r) 1 (inv (attr r 7))
 else denied r=pre r) /\
 drives (pre r) 1 (or2 (op(y r)) (op(na r))) /\ drives (na r) 1 (inv (attr r 6)) /\
 drives (y r) 1 (or2 (op(x r)) (op(sf r))) /\ drives (sf r) 1 (and2 (op(su r)) (node 93965)) /\
 drives (x r) 1 (or2 (op(reject r)) (op(uf r))) /\
 drives (uf r) 1 (and2 (op(usr r)) (op(nu r))) /\ drives (usr r) 1 (inv (node 93916)) /\
 drives (nu r) 1 (inv (attr r 4)) /\ drives (su r) 1 (and2 (op(md r)) (attr r 4)) /\
 drives (md r) 1 (VExprBinOp VBinEq (node 93916) (RV.lit 2 1)) /\ atwidth (xl r) 29 /\
 (if wr then drives (reject r) 1 (inv (attr r 2))
 else drives (reject r) 1 (and2 (op(nr r)) (op(nm r))) /\ drives (nr r) 1 (inv (attr r 1)) /\
 drives (nm r) 1 (inv (op(m r))) /\ drives (m r) 1 (and2 mxr_field (attr r 3))).
Lemma checked i:(i<7)%nat -> route (lane i) (Nat.leb 4 i).
Proof. intro I. do 7 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
End PipelineDataPermPins.
