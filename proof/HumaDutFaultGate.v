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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
From Huma Require Import HumaDutReadRoute HumaDutLdStep HumaDutNoWrite HumaDutRdLookup
 HumaDutGprPositiveLookup HumaDutLdClass HumaDutNpcFetch.
Module FaultGate.
Lemma code x : GprPositiveLookup.encoding x ->
  x mod 128=51 \/ x mod 128=19 \/ x mod 128=23 \/ x mod 128=55.
Proof. unfold GprPositiveLookup.encoding,GprPositiveLookup.legal. tauto. Qed.
Import NoWrite.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B:=(PhysicalGuard.read d st).
Lemma miss k p n c f :
 row_at cells p n = Some (eqn k (test (RV.lit 32 c) (expr f))) ->
 0<=c<2^32 -> word st 209152 mod 128 <> c mod 128 -> B k false.
Proof.
 intros T C N.
 destruct (mask d st f H) as [x [A X]].
  assert (F : B k ((c =? x mod 2^32))).
  { apply (compute _ _ H _ _ _ _ _ _ T).
    unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((c mod 2^32) =? (x mod 2^32))))) =
          value 1 (Z.b2z (c =? x mod 2^32))).
    rewrite (Z.mod_small _ _ C). destruct (_ =? _);reflexivity. }
 destruct (c =? x mod 2^32) eqn:V;[|exact F].
 exfalso. apply N. apply Z.eqb_eq in V. rewrite V.
 rewrite Z.mod_mod_divide by (exists 33554432;reflexivity). symmetry. exact X.
Qed.
Lemma right k p n a b :
 row_at cells p n=Some (eqn k (VExprBinOp VBinBAnd (node a) (node b))) ->
 forall q m, located q m a 1 -> B b false -> B k false.
Proof.
 intros T q m P Y. pose proof (gate_and _ _ H _ _ _ _ _ _ _ T (tap_bit _ _ H _ _ _ P) Y) as R.
 now rewrite andb_false_r in R.
Qed.
Lemma left k p n a b :
 row_at cells p n=Some (eqn k (VExprBinOp VBinBAnd (node a) (node b))) ->
 forall q m, located q m b 1 -> B a false -> B k false.
Proof. intros T q m P X. exact (gate_and _ _ H _ _ _ _ _ _ _ T X (tap_bit _ _ H _ _ _ P)). Qed.
Lemma drop k p n a b :
 row_at cells p n=Some (eqn k (VExprCond (node a) (RV.lit 1 0) (node b))) ->
 forall q m, located q m a 1 -> B b false -> B k false.
Proof.
 intros T q m P Y. pose proof (gate_drop _ _ H _ _ _ _ _ _ _ T (tap_bit _ _ H _ _ _ P) Y) as R.
 now rewrite andb_false_r in R.
Qed.
Lemma skip k p n a b c :
 row_at cells p n=Some (eqn k (VExprCond (node a) (node b) (node c))) ->
 forall q m, located q m b 1 -> B a false -> B c false -> B k false.
Proof.
 intros T q m P X Y.
 apply (compute _ _ H _ _ _ _ _ _ T).
 pose proof (tap_bit _ _ H _ _ _ P) as Z.
 unfold ev,node,RV.resize,RV.cast. cbn [evalExpr].
 unfold PhysicalGuard.read in X,Y,Z. rewrite X,Y,Z. reflexivity.
Qed.
Lemma zero k : B k false -> word st k=0.
Proof. intro X. unfold word. now rewrite (proj2 (PhysicalGuard.field _ _ _ _ X)). Qed.
End Circuit.
End FaultGate.
