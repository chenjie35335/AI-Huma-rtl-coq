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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNextWaves.
Import SqNextWaves.
From Huma Require Import HumaDutSqNextWaveCert.
Import SqNextWaveCert.
From Huma Require Import HumaDutSqNextWave HumaDutSqNextMonitors HumaDutPc.
Import SqNextWave SqNextSensors.
Module SqNextSensorCheck.
Definition inv f p g :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k w false None (VExprBinOp VBinBAnd (VExprCast m (VExprUniOp VUniNot x)) z)) =>
   (k =? id p) && (w =? 1) && same m (RV.num 1) && same x (ref g) && same z (RV.lit 1 1)
 | _ => false end.
Lemma inv_ok p g : inv cache p g = true ->
 route_eq cache p 1 (VExprUniOp VUniNot (ref g)).
Proof.
 unfold inv,route_eq. destruct (cache _ _) as [[k w b a e]|];[|discriminate].
 destruct b,a;try discriminate.
 repeat match goal with
 | |- context [match ?x with _ => _ end] => destruct x;try discriminate
 end.
 rewrite !andb_true_iff,!Z.eqb_eq.
 intros [[[[-> ->] A] B] C]. rewrite (sound _ _ A),(sound _ _ B),(sound _ _ C).
 reflexivity.
Qed.
Definition verify f n p :=
 let r := fst p in let g := fst (snd p) in let t := snd (snd p) in
 eqn f g 1 (VExprBinOp VBinLAnd (ref (issued r)) (ref t)) &&
 if Z.of_nat n =? 0 then inv f t (tag r)
 else eqn f t 1 (VExprBinOp VBinEq (ref (tag r)) (RV.lit 7 (Z.of_nat n))).
Lemma ok n p : verify cache n p = true -> phase cache n p.
Proof.
 unfold verify,phase,test. rewrite andb_true_iff. intros [A B]. split.
 - unfold route_eq. rewrite cached. exact (route_ok _ _ _ A).
 - destruct (Z.of_nat n =? 0);[now apply inv_ok|].
   unfold route_eq. rewrite cached. exact (route_ok _ _ _ B).
Qed.
Definition pair_eq (x y:Z*Z) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition run f b l :=
 let n := (8*l+b)%nat in let ts := taps n in
 (if List.list_eq_dec pair_eq (normalize (path b l)) (map bundle ts) then true else false) &&
 Nat.eqb (List.length ts) 4 && forallb (verify f n) ts.
Lemma table_checked : (let f := cache in forallb (fun b => forallb (run f b) (seq 0 16)) (seq 0 8)) = true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_ok n : List.length (taps n) = 4%nat -> map fst (taps n) = ports.
Proof.
 unfold taps. generalize (nth n keys []). intros [|a [|b [|c [|d tl]]]];try discriminate;reflexivity.
Qed.
Lemma checked b l : (b<8)%nat -> (l<16)%nat -> checks cache b l.
Proof.
 intros B L. pose proof table_checked as T. cbv zeta in T.
 rewrite forallb_forall in T. specialize (T b ltac:(apply in_seq;lia)).
 rewrite forallb_forall in T. specialize (T l ltac:(apply in_seq;lia)).
 unfold run in T. cbv zeta in T. rewrite !andb_true_iff,Nat.eqb_eq in T.
 destruct T as [[X Y] V]. unfold checks. cbv zeta.
 destruct (List.list_eq_dec _ _ _) in X;[|discriminate]. split;[assumption|].
 split;[now apply layout_ok|]. revert V. generalize (taps (8*l+b)).
 induction l0;[constructor|]. cbn [forallb fold_right]. rewrite andb_true_iff.
 intros [P Q]. split;[now apply ok|now apply IHl0].
Qed.
End SqNextSensorCheck.
