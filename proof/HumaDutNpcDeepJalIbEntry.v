From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPc.
Import Bus Pack.

From Huma Require Import HumaDutLoadCore HumaDutStqWrite.
Import LoadLogic.
From Huma Require Import HumaDutArb HumaDutArbGate HumaDutExMulMask.

From Huma Require Import HumaDutMatchExtract.

From Huma Require Import HumaDutNpcDeepJalIqInstr.
From Huma Require Import HumaDutNpcDeepJalIbFire HumaDutMatchPipe.
Import ExMulMask.
Module NpcDeepJalIbEntry.
Definition inst l:=NpcDeepJalIqInstr.stage l.
Definition last l:=nth (Z.to_nat l) [108203;108309;108412;108517;108621;108726;108830;173589] 0.
Definition field l:=Cat (pin (inst l) 129 (Z.to_nat (828+4*l)) 32)
 (Cat (Cat (pin (inst l+1) 129 (Z.to_nat (830+4*l)) 1) (pin 255825 862 1093 6))
      (Cat (Lit 3 l) (pin (last l) (if l=?7 then 345%nat else 351%nat) (Z.to_nat (Z.min 18 (12+l))) 1))).
Lemma fields l:0<=l<8 -> valid (field l).
Proof.
 intros B. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as i.
 do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Definition triple st l:=(word st (inst l),word st 255825,l).
Definition entry st l:=data st (field l).
Lemma packet d st l: observed d st -> 0<=l<8 ->
 MatchPipe.projection (entry st l) 11 4=triple st l.
Proof.
 intros H B. destruct (fields _ B) as (_&_&[_ I]&_).
 pose proof (proj1 (good_tap _ _ H 32 _ ltac:(lia) I)) as R.
 pose proof (proj1 (PhysicalPc.get _ _ H 255825 6 862 1093 ltac:(vm_compute;auto))) as Q.
 change (0<=word st (inst l)<2^32) in R.
 unfold entry,field,pin,MatchPipe.projection,MatchExtract.cut,triple.
 cbn [data width pick offset key].
 repeat (rewrite StqWrite.cut_split by lia; repeat match goal with |- context [if ?x then _ else _] => let v:=eval vm_compute in x in change x with v; cbn iota end).
 repeat rewrite StqWrite.cut_zero by lia. repeat rewrite Z.mod_small by lia. reflexivity.
Qed.
Definition expand43 e:=let two:=NpcDeepJalIbFire.dup 1 e in
 let eight:=NpcDeepJalIbFire.dup 4 (NpcDeepJalIbFire.dup 2 two) in
 join 43 32 (join 11 8 (join 3 2 e two) eight) (Arb.fill e).
Lemma expansion d st : expand d st 43 expand43.
Proof.
 intros e b T. pose proof (ArbGate.expand d st e b T) as V.
 pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) T T) as Q.
 pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) Q Q) as R.
 pose proof (Pack.evaluate_join d st 4 _ _ _ _ ltac:(lia) R R) as S.
 pose proof (join_value d st 1 2 _ _ _ _ ltac:(lia) ltac:(lia) T Q) as U.
 pose proof (join_value d st 3 8 _ _ _ _ ltac:(lia) ltac:(lia) U S) as W.
 pose proof (join_value d st 11 32 _ _ _ _ ltac:(lia) ltac:(lia) W V) as Y.
 destruct b;exact Y.
Qed.
End NpcDeepJalIbEntry.
