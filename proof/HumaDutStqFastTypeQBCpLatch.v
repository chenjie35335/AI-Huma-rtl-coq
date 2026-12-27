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
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBFire .
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQBGrantTree HumaDutStqFastTypeQBNow HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQCutTag HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBCpRead HumaDutStqFastTypeQBUnion.
From Huma Require Import HumaDutStqFastTypeQBCpPins HumaDutCapture.
Module StqFastTypeQBCpLatch.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBCpRead StqFastTypeQBCpPins StqFastTypeQBGrantTree.
Definition ctl i:=nth i [(ReadZero.L 159335 647 52);(ReadZero.L 159614 647 54);(ReadZero.L 159917 647 56);(ReadZero.L 160098 647 58);(ReadZero.L 160219 647 60);(ReadZero.L 160389 647 62);(ReadZero.L 160609 647 64);(ReadZero.L 160890 647 66);(ReadZero.L 161076 647 68);(ReadZero.L 161270 648 1);(ReadZero.L 161494 648 3);(ReadZero.L 161734 648 5);(ReadZero.L 161935 648 7);(ReadZero.L 162160 648 9);(ReadZero.L 162349 648 11);(ReadZero.L 162517 648 13);(ReadZero.L 162729 648 15);(ReadZero.L 162933 648 17);(ReadZero.L 163102 648 19);(ReadZero.L 163298 648 21);(ReadZero.L 163517 648 23);(ReadZero.L 163689 648 25);(ReadZero.L 163888 648 27);(ReadZero.L 164104 648 29);(ReadZero.L 164280 648 31);(ReadZero.L 164476 648 33);(ReadZero.L 164686 648 35);(ReadZero.L 164864 648 37);(ReadZero.L 165054 648 39);(ReadZero.L 165264 648 41);(ReadZero.L 165447 648 43)] (ReadZero.L 0 0 0).
Definition hold i:=nth i [(ReadZero.L 159347 23 880);(ReadZero.L 159636 23 881);(ReadZero.L 159948 23 882);(ReadZero.L 160105 23 883);(ReadZero.L 160220 23 884);(ReadZero.L 160400 23 885);(ReadZero.L 160634 23 886);(ReadZero.L 160907 23 887);(ReadZero.L 161100 23 888);(ReadZero.L 161285 23 889);(ReadZero.L 161511 23 890);(ReadZero.L 161751 23 891);(ReadZero.L 161946 23 892);(ReadZero.L 162184 23 893);(ReadZero.L 162359 23 894);(ReadZero.L 162529 23 895);(ReadZero.L 162753 23 896);(ReadZero.L 162944 23 897);(ReadZero.L 163114 23 898);(ReadZero.L 163316 23 899);(ReadZero.L 163531 23 900);(ReadZero.L 163701 23 901);(ReadZero.L 163895 23 902);(ReadZero.L 164115 23 903);(ReadZero.L 164285 23 904);(ReadZero.L 164493 23 905);(ReadZero.L 164709 23 906);(ReadZero.L 164881 23 907);(ReadZero.L 165072 23 908);(ReadZero.L 165281 23 909);(ReadZero.L 165461 23 910)] (ReadZero.L 0 0 0).
Definition nextreg i:=nth i [(ReadZero.L 159356 756 264);(ReadZero.L 159644 756 265);(ReadZero.L 159959 756 266);(ReadZero.L 160108 756 267);(ReadZero.L 160221 756 268);(ReadZero.L 160405 756 269);(ReadZero.L 160643 756 270);(ReadZero.L 160913 756 271);(ReadZero.L 161107 756 272);(ReadZero.L 161292 756 273);(ReadZero.L 161513 756 274);(ReadZero.L 161755 756 275);(ReadZero.L 161955 756 276);(ReadZero.L 162185 756 277);(ReadZero.L 162366 756 278);(ReadZero.L 162530 756 279);(ReadZero.L 162760 756 280);(ReadZero.L 162951 756 281);(ReadZero.L 163121 756 282);(ReadZero.L 163327 756 283);(ReadZero.L 163534 756 284);(ReadZero.L 163707 756 285);(ReadZero.L 163902 756 286);(ReadZero.L 164120 756 287);(ReadZero.L 164290 756 288);(ReadZero.L 164494 756 289);(ReadZero.L 164710 756 290);(ReadZero.L 164882 756 291);(ReadZero.L 165080 756 292);(ReadZero.L 165290 756 293);(ReadZero.L 165468 756 294)] (ReadZero.L 0 0 0).
Definition linkreg i:=nth i [(ReadZero.L 330674 763 171);(ReadZero.L 330666 763 172);(ReadZero.L 330629 763 173);(ReadZero.L 330621 763 174);(ReadZero.L 330609 763 175);(ReadZero.L 330607 763 176);(ReadZero.L 330605 763 177);(ReadZero.L 330603 763 178);(ReadZero.L 330601 763 179);(ReadZero.L 330599 763 180);(ReadZero.L 330596 763 181);(ReadZero.L 330594 763 182);(ReadZero.L 330592 763 183);(ReadZero.L 330590 763 184);(ReadZero.L 330588 763 185);(ReadZero.L 330586 763 186);(ReadZero.L 330583 763 187);(ReadZero.L 330581 763 188);(ReadZero.L 330579 763 189);(ReadZero.L 330577 763 190);(ReadZero.L 330575 763 191);(ReadZero.L 330573 763 192);(ReadZero.L 330570 763 193);(ReadZero.L 330568 763 194);(ReadZero.L 330531 763 195);(ReadZero.L 330523 763 196);(ReadZero.L 330512 763 197);(ReadZero.L 330509 763 198);(ReadZero.L 330504 763 199);(ReadZero.L 330501 763 200);(ReadZero.L 330497 763 201)] (ReadZero.L 0 0 0).
Definition pages:=[23;647;648;756;763]%nat.
Definition tree j:=Select.tree 1 (send 7 j) (send 6 j) (send 5 j) (send 4 j) (send 3 j) (send 2 j) (send 1 j) (send 0 j).
Definition muxed j:=VExprCond (op (ctl j)) (op (acc (pos 7 j))) (op (hold j)).
Definition link j:=VExprCond (node 2) (op (nextreg j)) (RV.lit 32 0).
Definition check f j:=
 driven f (ctl j) 1 (VExprUniOp VUniOr (tree j)) &&
 driven f (hold j) 32 (both (op (bank j)) (node 165459)) &&
 driven f (nextreg j) 32 (muxed j) && driven f (linkreg j) 32 (link j).
Lemma all : (let f:=WbRobMask.cache pages in forallb (check f) (seq 0 31))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins j : (j<31)%nat ->
 drives (ctl j) 1 (VExprUniOp VUniOr (tree j)) /\
 drives (hold j) 32 (both (op (bank j)) (node 165459)) /\
 drives (nextreg j) 32 (muxed j) /\ drives (linkreg j) 32 (link j).
Proof.
 intros J. pose proof all as X. cbv zeta in X.
 apply forallb_forall with (x:=j) in X;[|apply in_seq;lia].
 unfold check in X. rewrite !andb_true_iff in X. destruct X as [[[A B] C] D].
 exact (conj (sound pages _ _ _ A) (conj (sound pages _ _ _ B)
 (conj (sound pages _ _ _ C) (sound pages _ _ _ D)))).
Qed.
Definition ctap p:=Tap (id p) 32 None (page p) (idx p).
Lemma flip j : (j<31)%nat -> Capture.ff 32 (ctap (bank j)) (ctap (linkreg j)).
Proof. intro J. do 31 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
End StqFastTypeQBCpLatch.
