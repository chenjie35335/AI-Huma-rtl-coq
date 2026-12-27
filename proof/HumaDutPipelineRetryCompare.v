From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutResultCheck HumaDutShiftCheck HumaDutExLoadResponse
 HumaDutStqFastTypeQBHeldFeedback.

Import StqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineRetryPins.
Module PipelineRetryCompare.
Import PipelineRetryPins.
Lemma verified i n:(14<=i<18)%nat -> (n<6)%nat -> checks (ResultCheck.cache mask) i n=true.
Proof.
 intros I N. exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) cert i ltac:(apply in_seq;lia)) n ltac:(apply in_seq;lia)).
Qed.
Section Eval.
Variables d st:State.
Hypothesis H:observed d st.
Lemma compared k a b x y t:
 drives k 1 (VExprBinOp t (join 2 1 (RV.lit 1 (Z.b2z x)) (op a)) (join 2 1 (RV.lit 1 (Z.b2z y)) (op b))) ->
 atwidth a 1 -> atwidth b 1 -> y=false -> flag st (id b)=false -> (t=VBinLt \/ t=VBinEq /\ flag st (id a)=true) ->
 flag st (id k)=false.
Proof.
 intros R A B -> Y T. pose proof (tap_bit _ _ H _ _ _ A) as U. pose proof (tap_bit _ _ H _ _ _ B) as V.
 rewrite Y in V. apply (ReadRoute.bit_value d st _ _). apply (Frame.compute _ _ H _ _ _ _ _ _ R).
 unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in U,V.
 rewrite U,V. destruct T as [->|[-> E]];[|rewrite E];destruct x,(flag st (id a));reflexivity.
Qed.
Definition lowest i:=flag st (id (key i))=false /\ forall l,(14<=l<i)%nat -> flag st (id (key l))=true.
Lemma clear i n:(14<=i<18)%nat -> (n<6)%nat -> lowest i -> flag st (id (block (at_ i n)))=false.
Proof.
 intros I N [V E]. pose proof (verified _ _ I N) as F. unfold checks in F. cbv zeta in F.
 rewrite !andb_true_iff in F. destruct F as [[[[[[A B] T] D] G] X] Y].
 apply ShiftCheck.width_ok in A,B,T. apply ShiftCheck.drive_ok in G,X.
 assert (S:side i=false) by (unfold side;rewrite (proj2 (Nat.ltb_lt _ _) (proj2 I));reflexivity).
 pose proof (compared _ _ _ _ _ _ X B A S V (or_introl eq_refl)) as LT.
 destruct (flag st (id (block (at_ i n)))) eqn:L;[|reflexivity].
 destruct (Nat.ltb (other i n) i) eqn:U.
 2:{ apply Z.eqb_eq in Y. assert (W:PhysicalGuard.read d st (id (cmp (at_ i n))) false).
     { rewrite Y. pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ X)) as P. now rewrite LT in P. }
     rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G (tap_bit _ _ H _ _ _ T) W)),andb_false_r in L. discriminate. }
 apply Nat.ltb_lt in U. apply andb_prop in Y as [Z0 K]. apply ShiftCheck.drive_ok in Z0,K.
 assert (Z1:(14<=other i n<i)%nat) by (unfold other in *;destruct (Nat.ltb (n+14) i);lia).
 pose proof (compared _ _ _ _ _ _ Z0 B A S V (or_intror (conj eq_refl (E _ Z1)))) as EQ.
 pose proof (proj2 (high _ _ H _ _ _ G T (width_of _ _ _ K) L)) as C.
 destruct (split_or _ _ H _ _ _ K (width_of _ _ _ X) (width_of _ _ _ Z0) C);congruence.
Qed.
Lemma mux i n:(14<=i<18)%nat -> (n<6)%nat ->
 drives (sel (at_ i n)) 1 (VExprCond (op (block (at_ i n))) (RV.lit 1 0) (prior i n)) /\
 atwidth (block (at_ i n)) 1.
Proof.
 intros I N. pose proof (verified _ _ I N) as F. unfold checks in F. cbv zeta in F.
 rewrite !andb_true_iff in F. destruct F as [[[[[[_ _] _] D] G] _] _].
 exact (conj (ShiftCheck.drive_ok _ _ _ _ D) (width_of _ _ _ (ShiftCheck.drive_ok _ _ _ _ G))).
Qed.
Lemma passes i n:(14<=i<18)%nat -> (n<6)%nat -> lowest i -> flag st (id (sel (at_ i n)))=true.
Proof.
 intro I. induction n as [|n IH];intros N F.
 - destruct (mux _ _ I N) as [D V].
   unfold flag. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 1 ltac:(lia) D
      (tap_bit _ _ H _ _ _ V) ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])),
      (clear _ _ I N F). reflexivity.
 - destruct (mux _ _ I N) as [D V].
   unfold flag. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D
      (tap_bit _ _ H _ _ _ V) ltac:(split;[lia|reflexivity])
      (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 (mux i n I ltac:(lia)))))),
      (clear _ _ I N F). exact (IH ltac:(lia) F).
Qed.
End Eval.
End PipelineRetryCompare.
