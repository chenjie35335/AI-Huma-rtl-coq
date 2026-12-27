From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

From Huma Require Import HumaDutFrame HumaDutSelect HumaDutPack HumaDutPtwNext HumaDutMatchPipeEdge HumaDutMatchFtqLogic
 HumaDutRobFlags HumaDutReadTree HumaDutPtwNextDirect HumaDutNpcDeepIqBranch HumaDutExMulMask.
Import Frame Select Pack.
Module PipelineLoadHeldMmLlcEntryPins.
Definition line i k:=k+16*Z.of_nat i.
Definition cell i k:=L (line i k) 872 (Z.to_nat (line i k-268678)).
Definition alloc (i:nat):=Tap 196854 8 (Some (Z.of_nat i)) 250 1004.
Definition mux i k prev:=VExprCond (tap_expr 1 (alloc i)) (node prev) (node (line i k)).
Definition ff r w v:=Capture.ff w (ExMulCapture.direct r w) (ExMulCapture.direct v w).
Definition ids (i:nat):=nth i [
 (L 322278 254 63);
 (L 286875 254 57);
 (L 282782 254 51);
 (L 276660 254 45);
 (L 324922 254 87);
 (L 323931 254 81);
 (L 322482 254 75);
 (L 322316 254 69)] (L 0 0 0).
Definition masters (i:nat):=nth i [
 (L 322279 254 64);
 (L 286876 254 58);
 (L 282783 254 52);
 (L 276661 254 46);
 (L 324923 254 88);
 (L 323932 254 82);
 (L 322483 254 76);
 (L 322317 254 70)] (L 0 0 0).
Definition rst (i:nat):=nth i [
 (L 322301 380 698);
 (L 287425 380 704);
 (L 284609 380 710);
 (L 276976 380 716);
 (L 276541 380 722);
 (L 324616 380 728);
 (L 323263 380 734);
 (L 322351 380 741)] (L 0 0 0).
Definition put (i:nat):=nth i [
 (L 196974 379 118);
 (L 197038 379 119);
 (L 197101 379 120);
 (L 197167 379 121);
 (L 197232 379 122);
 (L 197295 379 123);
 (L 197360 379 124);
 (L 197424 379 125)] (L 0 0 0).
Definition hold (i:nat):=nth i [
 (L 196973 377 48);
 (L 197037 377 49);
 (L 197100 377 50);
 (L 197165 377 51);
 (L 197231 377 52);
 (L 197294 377 53);
 (L 197359 377 54);
 (L 197423 377 55)] (L 0 0 0).
Definition remain (i:nat):=nth i [
 (L 196972 365 66);
 (L 197036 365 67);
 (L 197099 365 68);
 (L 197164 365 69);
 (L 197230 365 70);
 (L 197293 365 71);
 (L 197358 365 72);
 (L 197422 365 73)] (L 0 0 0).

Definition wired i:=
 proper 1 (alloc i) /\
 ff (cell i 268693) 4 (ids i) /\ ff (cell i 268696) 2 (masters i) /\ ff (cell i 268702) 1 (rst i) /\
 atwidth (cell i 268693) 4 /\ atwidth (cell i 268696) 2 /\ atwidth (cell i 268702) 1 /\ atwidth (remain i) 1 /\
 drives (ids i) 4 (mux i 268693 268685) /\ drives (masters i) 2 (mux i 268696 268688) /\
 drives (rst i) 1 (keep 1 (op (put i))) /\
 drives (put i) 1 (VExprBinOp VBinLOr (op (hold i)) (tap_expr 1 (alloc i))) /\
 drives (hold i) 1 (la (op (cell i 268702)) (op (remain i))).
Lemma pins i:(i<8)%nat -> wired i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
End PipelineLoadHeldMmLlcEntryPins.
