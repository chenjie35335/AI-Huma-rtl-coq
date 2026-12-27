From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutStore HumaDutBus.
Import ListNotations NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutStq HumaDutStqStaBare HumaDutStqStaRequest.
Import StqStaRequest StqStaBare.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbMux.
From Huma Require Import HumaDutPipelineLoadPaMode HumaDutPipelineLoadPaWire HumaDutLoadCore.
Module NpcDeepLoadTlbLane.
Import NpcDeepStaTlbMux.
Definition path_at i:=(14+i)%nat.
Definition valid st l:=LoadLogic.flag st (id(PipelineLoadPaWire.valid l))=true.
Definition addr st l:=word st (id(PipelineLoadPaMode.out_pa (PipelineLoadPaMode.row l))).
Record pins:=P { off:link; noncanon:link; hit:link; ok:link; hi:link; lo:link; unused1:link; lo1:link; lo2:link; code:link; unused2:link; out_:link; stage1:link; stage2:link; unused3:link; stage3:link; unused4:link; result:link }.
Definition wires i:=
  if Nat.eqb i 0 then P (L 90571 565 128) (L 90572 568 580) (L 90573 577 510) (L 95942 788 67) (L 288326 788 12) (L 288479 788 11) (L 370826 3 1654) (L 288460 787 913) (L 288459 787 866) (L 288351 787 822) (L 370827 3 1655) (L 288463 787 868) (L 288462 787 823) (L 288348 787 798) (L 370743 3 1571) (L 288347 787 769) (L 370742 3 1570) (L 288346 787 745)
 else  if Nat.eqb i 1 then P (L 91119 566 103) (L 91120 568 809) (L 91121 766 605) (L 95961 788 234) (L 287035 788 49) (L 287188 788 48) (L 370219 3 1047) (L 287170 787 947) (L 287169 787 900) (L 287060 787 855) (L 370220 3 1048) (L 287172 787 902) (L 287171 787 856) (L 287056 787 812) (L 370140 3 968) (L 287055 787 786) (L 370139 3 967) (L 287054 787 757)
 else  if Nat.eqb i 2 then P (L 91660 566 517) (L 91661 569 34) (L 91662 786 62) (L 95980 788 367) (L 286477 788 55) (L 286630 788 54) (L 369938 3 766) (L 286612 788 1) (L 286611 787 903) (L 286501 787 857) (L 369939 3 767) (L 286614 787 905) (L 286613 787 858) (L 286498 787 814) (L 369859 3 687) (L 286497 787 788) (L 369858 3 686) (L 286496 787 759)
 else  P (L 92189 566 931) (L 92190 569 233) (L 92191 787 773) (L 95999 794 738) (L 285859 794 721) (L 286010 794 720) (L 369640 3 468) (L 285992 794 702) (L 285991 794 488) (L 285883 794 267) (L 369641 3 469) (L 285994 794 863) (L 285993 794 812) (L 285880 794 759) (L 369565 3 393) (L 285878 794 741) (L 369564 3 392) (L 285877 794 723)
.
Definition layout i:=let r:=wires i in let a:=path_at i in
 id (off r)=id (PipelineLoadPaMode.u (PipelineLoadPaMode.row a)) /\ id (ok r)=id (PipelineLoadPaMode.e (PipelineLoadPaMode.row a)) /\
 id (out_ r)=id (PipelineLoadPaMode.out_pa (PipelineLoadPaMode.row a)) /\
 atwidth (off r) 1 /\ atwidth (noncanon r) 1 /\ atwidth (hi r) 1 /\ atwidth (result r) 32 /\
 drives (ok r) 1 (VExprBinOp VBinEq (join 2 1 (op (hi r)) (op (lo r))) (RV.lit 2 1)) /\
 drives (lo r) 1 (VExprCond (op (off r)) (RV.lit 1 1) (op (lo1 r))) /\
 bypassed 1 (lo1 r) (off r) (unused1 r) (lo2 r) /\
 drives (lo2 r) 1 (VExprCond (op (noncanon r)) (RV.lit 1 0) (tap_expr 1 (t (code r) 2 0))) /\
 proper 1 (t (code r) 2 0) /\
 bypassed 32 (out_ r) (off r) (unused2 r) (stage1 r) /\
 reject 32 (stage1 r) (noncanon r) (stage2 r) /\
 bypassed 32 (stage2 r) (off r) (unused3 r) (stage3 r) /\
 bypassed 32 (stage3 r) (noncanon r) (unused4 r) (result r).
Lemma checked i:(i<4)%nat -> layout i.
Proof. destruct i as [|[|[|[|i]]]];intro I;try lia;vm_compute;repeat constructor;discriminate. Qed.
End NpcDeepLoadTlbLane.
