From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero Pack Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutReclaim HumaDutCsrIrq.

From Huma Require Import HumaDutGprIqOneHot HumaDutGprIqLayout HumaDutGprIqExclusive.
From Huma Require Import HumaDutCsrPathRowLaunch.
From Huma Require Import HumaDutGprIqExclusive HumaDutGprIqOneHot HumaDutMatchFtqLogic.

From Huma Require Import HumaDutArbGate HumaDutReadRoute.
Module StqFastTypeQBHeldTaken.
Import ReadZero MatchFtqBus GprIqLayout CsrPathRowLaunch.
Definition granted l:=nth l [L 16329 504 891;L 16488 504 926;L 16647 504 961;L 16804 504 996;L 16962 505 8;L 17117 505 43] z.
Definition union l:=nth l [L 16329 504 891;L 17118 507 277;L 17119 509 755;L 17120 511 518;L 17121 513 587;L 17122 517 688] z.
Definition gate l:=b (lane l).
Lemma ports l : (l<6)%nat -> atwidth (GprIqOneHot.out l) 64 /\ atwidth (union l) 64 /\
 drives (granted l) 64 (VExprBinOp VBinBAnd (op (GprIqOneHot.out l)) (GprIqExclusive.spread (gate l))).
Proof. intro J. do 6 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Lemma step l : (l<5)%nat ->
 drives (union (S l)) 64 (VExprBinOp VBinBOr (op (union l)) (op (granted (S l)))).
Proof. intro J. do 5 (destruct l;[vm_compute;auto|]);lia. Qed.
Section Step.
Variables d st:State.
Hypothesis H:observed d st.
Definition val a:=word st (id a).
Lemma accepted l : (l<6)%nat -> flag st (emit l)=true -> flag st (id (gate l))=true.
Proof.
 intro J. destruct (wires l J) as (_&_&_&_&_&_&B&K&C&U&F).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ K)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ B))) as C0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ F C0 (tap_bit _ _ H _ _ _ U)) as F0.
 unfold emit,gate. rewrite (ReadRoute.bit_value _ _ _ _ F0),!andb_true_iff. tauto.
Qed.
Lemma qualified l i : (l<6)%nat -> (i<64)%nat -> flag st (emit l)=true ->
 pick st 1 (take l i)=1 -> Z.testbit (val (granted l)) (Z.of_nat i)=true.
Proof.
 intros J I E T. destruct (ports _ J) as [A [_ B]].
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (wires l J)))))))))) as X.
 pose proof (accepted _ J E) as F. unfold gate in F. rewrite F in X.
 pose proof (ArbGate.expand d st (op (b (lane l))) _ X) as Y.
 assert (Q:good d st 64 (GprIqExclusive.spread (b (lane l))) (2^64-1)).
 { pose proof (Pack.evaluate_join d st 32 _ _ _ _ ltac:(lia) Y Y) as R. split;[lia|exact R]. }
 pose proof (wiring _ _ H _ _ _ _ _ _ B ltac:(lia)
   (clear_bits _ _ 64 ltac:(lia) (op (GprIqOneHot.out l)) _ _ _ (PhysicalPc.get _ _ H _ _ _ _ A) Q)) as U.
 change (bitSlice (word st (id (GprIqOneHot.out l))) (Z.of_nat i) (Z.of_nat i+1)=1) in T.
 apply Z.eqb_eq in T. rewrite Reclaim.extract in T by lia.
 unfold val. rewrite (same _ _ _ _ _ U),Z.land_spec,T. replace (2^64-1) with (Z.ones 64) by reflexivity. rewrite Z.ones_spec_low by lia. reflexivity.
Qed.
Lemma update l : (l<5)%nat -> val (union (S l))=Z.lor (val (union l)) (val (granted (S l))).
Proof.
 intro J. pose proof (proj1 (proj2 (ports l ltac:(lia)))) as A.
 pose proof (width_of _ _ _ (proj2 (proj2 (ports (S l) ltac:(lia))))) as B.
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ (step l J) ltac:(lia)
   (set_bits _ _ 64 ltac:(lia) (op (union l)) (op (granted (S l))) _ _
      (PhysicalPc.get _ _ H _ _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ B)))).
Qed.
Lemma accum l p x : (l<=p<6)%nat -> Z.testbit (val (granted l)) x=true ->
 Z.testbit (val (union p)) x=true.
Proof.
 intros J A. induction p as [|p IH].
 - replace l with 0%nat in A by lia. exact A.
 - rewrite update,Z.lor_spec by lia. apply orb_true_iff.
   destruct (Nat.eq_dec l (S p)) as [->|N];[auto|left;apply IH;lia].
Qed.
End Step.
End StqFastTypeQBHeldTaken.
