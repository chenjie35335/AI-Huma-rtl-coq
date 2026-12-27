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

From Huma Require Import HumaDutReadBank.
From Huma Require Import HumaDutFtqPcRows0.
Import FtqPcRows0.
From Huma Require Import HumaDutFtqPcRows1.
Import FtqPcRows1.
From Huma Require Import HumaDutFtqPcRows2.
Import FtqPcRows2.
From Huma Require Import HumaDutFtqPcRows3.
Import FtqPcRows3.
From Huma Require Import HumaDutFtqPcRows4.
Import FtqPcRows4.
From Huma Require Import HumaDutFtqPcRows5.
Import FtqPcRows5.
From Huma Require Import HumaDutFtqPcRows6.
Import FtqPcRows6.
From Huma Require Import HumaDutFtqPcRows7.
Import FtqPcRows7.
Module FtqPcBank.
Import Bus Pack Select ReadBank.
Definition vector := (join 16384 8192 (join 8192 4096 (join 4096 2048 (join 2048 1024 (full g0) (full g1)) (join 2048 1024 (full g2) (full g3))) (join 4096 2048 (join 2048 1024 (full g4) (full g5)) (join 2048 1024 (full g6) (full g7)))) (join 8192 4096 (join 4096 2048 (join 2048 1024 (full g8) (full g9)) (join 2048 1024 (full g10) (full g11))) (join 4096 2048 (join 2048 1024 (full g12) (full g13)) (join 2048 1024 (full g14) (full g15))))).
Definition contents st := (((((words st g0) ++ (words st g1)) ++ ((words st g2) ++ (words st g3))) ++ (((words st g4) ++ (words st g5)) ++ ((words st g6) ++ (words st g7)))) ++ ((((words st g8) ++ (words st g9)) ++ ((words st g10) ++ (words st g11))) ++ (((words st g12) ++ (words st g13)) ++ ((words st g14) ++ (words st g15)))))%list.
Lemma packed_vector d st (H:observed d st) : packed d st 32 16384 vector (contents st).
Proof. exact (branch d st 32 8192 _ _ _ _ ltac:(lia) (branch d st 32 4096 _ _ _ _ ltac:(lia) (branch d st 32 2048 _ _ _ _ ltac:(lia) (branch d st 32 1024 _ _ _ _ ltac:(lia) (packed_full d st H _ checked0) (packed_full d st H _ checked1)) (branch d st 32 1024 _ _ _ _ ltac:(lia) (packed_full d st H _ checked2) (packed_full d st H _ checked3))) (branch d st 32 2048 _ _ _ _ ltac:(lia) (branch d st 32 1024 _ _ _ _ ltac:(lia) (packed_full d st H _ checked4) (packed_full d st H _ checked5)) (branch d st 32 1024 _ _ _ _ ltac:(lia) (packed_full d st H _ checked6) (packed_full d st H _ checked7)))) (branch d st 32 4096 _ _ _ _ ltac:(lia) (branch d st 32 2048 _ _ _ _ ltac:(lia) (branch d st 32 1024 _ _ _ _ ltac:(lia) (packed_full d st H _ checked8) (packed_full d st H _ checked9)) (branch d st 32 1024 _ _ _ _ ltac:(lia) (packed_full d st H _ checked10) (packed_full d st H _ checked11))) (branch d st 32 2048 _ _ _ _ ltac:(lia) (branch d st 32 1024 _ _ _ _ ltac:(lia) (packed_full d st H _ checked12) (packed_full d st H _ checked13)) (branch d st 32 1024 _ _ _ _ ltac:(lia) (packed_full d st H _ checked14) (packed_full d st H _ checked15))))). Qed.
End FtqPcBank.
