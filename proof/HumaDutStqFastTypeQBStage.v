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
Module StqFastTypeQBStage.
Definition new_decode i:=nth i [(ReadZero.L 153918 540 459);(ReadZero.L 154572 584 858);(ReadZero.L 155215 586 123);(ReadZero.L 155884 619 258);(ReadZero.L 156638 620 646);(ReadZero.L 157318 621 736);(ReadZero.L 158048 623 110);(ReadZero.L 158661 640 20)] (ReadZero.L 0 0 0).
Definition saved_decode i:=nth i [(ReadZero.L 256302 863 220);(ReadZero.L 256331 863 249);(ReadZero.L 256360 863 278);(ReadZero.L 256389 863 307);(ReadZero.L 256418 863 336);(ReadZero.L 256447 863 365);(ReadZero.L 256476 863 394);(ReadZero.L 256505 863 423)] (ReadZero.L 0 0 0).
Definition new_rename i:=nth i [(ReadZero.L 7106 23 713);(ReadZero.L 7123 23 715);(ReadZero.L 7140 23 717);(ReadZero.L 7158 23 719);(ReadZero.L 7175 23 721);(ReadZero.L 7192 23 723);(ReadZero.L 7209 23 725);(ReadZero.L 7226 23 727)] (ReadZero.L 0 0 0).
Definition held_rename i:=nth i [(ReadZero.L 7105 23 712);(ReadZero.L 7122 23 714);(ReadZero.L 7139 23 716);(ReadZero.L 7156 23 718);(ReadZero.L 7174 23 720);(ReadZero.L 7191 23 722);(ReadZero.L 7208 23 724);(ReadZero.L 7225 23 726)] (ReadZero.L 0 0 0).
Definition muxed i:=nth i [(ReadZero.L 167715 756 258);(ReadZero.L 167732 777 352);(ReadZero.L 167746 777 353);(ReadZero.L 167754 777 354);(ReadZero.L 167764 777 355);(ReadZero.L 167770 777 356);(ReadZero.L 167795 777 357);(ReadZero.L 167813 777 358)] (ReadZero.L 0 0 0).
Definition saved_rename i:=nth i [(ReadZero.L 235500 848 859);(ReadZero.L 235535 848 894);(ReadZero.L 235570 848 929);(ReadZero.L 235605 848 964);(ReadZero.L 235640 848 999);(ReadZero.L 235675 848 1034);(ReadZero.L 235710 848 1069);(ReadZero.L 235745 848 1104)] (ReadZero.L 0 0 0).
Definition off i:=1273-Z.of_nat i*178.
Definition clear:=ReadZero.L 53181 5 881.
Definition tapped i:=Tap (output_key i) 178 (Some 27) (page (dest (decode_stage i))) (idx (dest (decode_stage i))).
Definition wiring i :=
 let r:=rename_stage i in let d:=decode_stage i in
 seek (fresh r) 21 32=Some (id (new_rename i),0) /\
 seek (stale r) 21 32=Some (id (held_rename i),0) /\
 seek (fresh d) 27 32=Some (id (new_decode i),0) /\
 seek (stale d) 27 32=Some (id (saved_decode i),0) /\
 seek bus (off i) 32=Some (id (muxed i),0) /\
 id (saved_rename i)=Stq.id (StqFastTypeQBMatrix.stage i) /\
 drives (muxed i) 32 (VExprBinOp VBinBAnd (tap_expr 32 (tapped i)) (op clear)) /\
 drives (new_rename i) 32 (VExprBinOp VBinBAnd (op (saved_decode i)) (op clear)) /\
 drives (held_rename i) 32 (VExprBinOp VBinBAnd (op (saved_rename i)) (op clear)) /\
 proper 32 (tapped i) /\ atwidth (new_decode i) 32 /\ atwidth (saved_decode i) 32 /\ atwidth (saved_rename i) 32 /\
 d_ff i 32 (id (saved_decode i)) (off i) /\ MatchPipeEdge.r_ff 32 (id (saved_rename i)) i 21.
Lemma pins i : (i<8)%nat -> wiring i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
End StqFastTypeQBStage.
