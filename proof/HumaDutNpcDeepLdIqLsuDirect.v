From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect.
Import Frame Select.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutReadZero HumaDutPc.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutExLoadQueue HumaDutExLoadBits.
From Huma Require Import HumaDutNpcDeepLdMask.

Module NpcDeepLdIqLsuDirect.
Import ReadZero NpcDeepLdMask ExLoadQueue.
Definition d0:=mk 0 (L 94368 96 82) (L 95710 12 1163) (L 282481 129 809) (L 282482 122 231) (L 232039 124 281).
Definition d1:=mk 1 (L 94366 96 81) (L 95709 12 1097) (L 282482 122 231) (L 282483 115 168) (L 232038 119 257).
Definition d2:=mk 2 (L 94364 96 80) (L 95708 12 1031) (L 282483 115 168) (L 282484 105 355) (L 232037 110 53).
Definition d3:=mk 3 (L 94362 96 79) (L 95707 12 965) (L 282484 105 355) (L 0 0 0) (L 0 0 0).
Definition portset:=[d0;d1;d2;d3].
Definition wired c:=atwidth (fire c) 1 /\ atwidth (first (data c)) 6 /\ drives (one c) 64 (shift (first (data c))).
Lemma known:Forall wired portset.
Proof. do 4 (apply Forall_cons;[vm_compute;repeat constructor|]);constructor. Qed.
Definition hit st q c:=flag st (id (fire c)) && (word st (id (first (data c)))=?q).
Definition node_ok c :=
 atwidth (previous c) 64 /\
 drives (merged c) 64 (ExLoadBits.either (op (previous c)) (op (one c))) /\
 drives (requests c) 64 (VExprCond (op (fire c)) (op (merged c)) (op (previous c))).
Lemma cert:node_ok d0 /\ node_ok d1 /\ node_ok d2 /\
 drives (requests d3) 64 (VExprCond (op (fire d3)) (op (one d3)) (RV.lit 64 0)).
Proof. vm_compute;repeat constructor. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variables q:Z.
Hypothesis Q:0<=q<64.
Lemma mask c:wired c -> 0<=q<64 ->
 Z.testbit (word st (id (one c))) q=(word st (id (first (data c)))=?q).
Proof.
 intros (_&A&D) B. rewrite (shifted _ _ H _ _ A D),Z.shiftl_spec by lia.
 destruct (word st (id (first (data c)))=?q) eqn:Y.
 - apply Z.eqb_eq in Y. rewrite Y,Z.sub_diag. reflexivity.
 - apply Z.eqb_neq in Y. destruct (q-word st (id (first (data c)))) eqn:E;[lia|destruct p;reflexivity|reflexivity].
Qed.
Lemma path c : wired c -> node_ok c ->
 Z.testbit (word st (id (requests c))) q =
 hit st q c || Z.testbit (word st (id (previous c))) q.
Proof.
 intros C (W&D&E). pose proof C as (T&_&Y).
 assert (A:good d st 64 (op (previous c)) (word st (id (previous c))))
   by exact (PhysicalPc.get _ _ H _ _ _ _ W).
 assert (B:good d st 64 (op (one c)) (word st (id (one c))))
   by exact (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Y)).
 pose proof (ExLoadBits.drive _ _ H _ 64 _ _ ltac:(lia) D
   (ExLoadBits.disjunction _ _ _ _ _ _ _ (ExLoadBits.from_good _ _ _ _ _ A) (ExLoadBits.from_good _ _ _ _ _ B)) q Q) as X.
 unfold ExLoadBits.test in X.
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ E ltac:(lia)
    (tap_bit _ _ H _ _ _ T) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)) A) as M.
 rewrite (ExLoadMux.write _ _ H (requests c) _ _ (width_of _ _ _ E) (proj2 M)).
 unfold hit. destruct (flag st (id (fire c)));[|reflexivity].
 rewrite X,(mask _ C Q),orb_comm. reflexivity.
Qed.
Lemma tail : Z.testbit (word st (id (requests d3))) q=hit st q d3.
Proof.
 pose proof (proj1 (Forall_forall _ _) known d3 ltac:(right;right;right;now left)) as C.
 pose proof C as (T&_&Y). pose proof (proj2 (proj2 (proj2 cert))) as E.
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ 0 E ltac:(lia)
    (tap_bit _ _ H _ _ _ T) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Y))
    ltac:(split;[lia|reflexivity])) as M.
 rewrite (ExLoadMux.write _ _ H (requests d3) _ _ (width_of _ _ _ E) (proj2 M)).
 unfold hit. destruct (flag st (id (fire d3)));[exact (mask _ C Q)|apply Z.bits_0].
Qed.
Theorem actual : Z.testbit (word st 282481) q=existsb (hit st q) portset.
Proof.
 pose proof (proj1 (Forall_forall _ _) known) as W. destruct cert as (A&B&C&_).
 pose proof (path d0 (W d0 ltac:(now left)) A) as Y.
 change (Z.testbit (word st (id (requests d0))) q=hit st q d0 || Z.testbit (word st (id (requests d1))) q) in Y.
 change (Z.testbit (word st (id (requests d0))) q= existsb (hit st q) portset).
 rewrite Y,(path d1 (W d1 ltac:(right;now left)) B).
 change (hit st q d0 || (hit st q d1 || Z.testbit (word st (id (requests d2))) q) = existsb (hit st q) portset).
 rewrite (path d2 (W d2 ltac:(right;right;now left)) C).
 change (hit st q d0 || (hit st q d1 || (hit st q d2 || Z.testbit (word st (id (requests d3))) q)) = existsb (hit st q) portset).
 rewrite tail. cbn [portset existsb]. rewrite orb_false_r. reflexivity.
Qed.
End Circuit.

End NpcDeepLdIqLsuDirect.
