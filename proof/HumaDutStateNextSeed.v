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
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutStateNextSeedRows HumaDutStateNextArray HumaDutStateNextWindow
 HumaDutStateNextDepth HumaDutStateNextReuse HumaDutResetPropagate HumaDutPack
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutEdgeRetire.
Module StateNextSeed.
Import Frame NativeStore Bus StateNextSeedRows.
Lemma data_bus d st : observed d st -> rd d st 2=value 1 0 -> word st 278783=seed.
Proof.
 intros H R. pose proof (ExDivZero.prepared locations) as C.
 destruct (ResetEval.eval d st _ _ false false H C (ResetPropagate.empty st) R ltac:(discriminate)
    _ _ ready) as [z [E _]].
 assert (B:rd d st 278783=value 896 seed).
 { apply (compute _ _ H _ _ _ _ _ _ source). apply Pack.resize_same;[lia|exact small|].
   unfold ev in *. cbn [evalExpr]. rewrite E. unfold node. cbn [evalExpr]. unfold rd in R. rewrite R. reflexivity. }
 rewrite Frame.read_eq in B by exact (proj1 (Frame.lookup _ _ H _ _ _ source)).
 unfold word. rewrite B. reflexivity.
Qed.
Lemma value_at d st next j : observed d st -> DutEdge.updates d st next ->
 word st 278783=seed -> 0<=j<128 -> StateNextArray.data next j=if j<?95 then j+33 else 0.
Proof.
 intros H U V J. pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat j) ltac:(apply in_seq;lia)) as B.
 unfold slot in B. rewrite Z2Nat.id in B by lia.
 destruct (ExDivZero.get _ _) as [[[p n] [k w [] [a|] y]]|] eqn:E;try discriminate.
 apply andb_true_iff in B as [B W]. apply andb_true_iff in B as [A T].
 apply Z.eqb_eq in W,A. apply ExDivShape.same_ok in T. subst w y.
 destruct (ExDivZero.prepared locations _ _ _ _ E) as [Row K]. cbn [RV.lhs] in K. subst k.
 assert (P:proper 7 (slice j)).
 { split;[unfold slice,located;cbn [page index key size];rewrite source;split;reflexivity|].
   cbn [slice offset size];lia. }
 destruct (good_tap d st H 7 _ ltac:(lia) P) as [Le Q].
 pose proof (U _ _ _ Row eq_refl eq_refl _ (Pack.resize_same _ _ 7 _ _ ltac:(lia) Le Q)) as G.
 cbn [RV.lhs] in G. unfold StateNextArray.data,word. rewrite G.
 change (pick st 7 (slice j)=if j<?95 then j+33 else 0). cbn [pick slice key offset]. rewrite V. exact W.
Qed.
Lemma counter d st next key drv src z p n u v r:
 observed d st -> DutEdge.updates d st next -> rd d st 2=value 1 0 ->
 row_at cells 863 n=Some (EdgeRetire.register key 7 drv) ->
 row_at cells p u=Some (assignment drv 7 (VExprCond (node 2) (node src) (RV.lit 7 z))) ->
 located v r src 7 -> 0<=z<128 -> word next key=z.
Proof.
 intros H U R A B D Z. destruct (typed _ _ H _ _ _ _ D) as [E [y [Y F]]].
 pose proof (RobHead.g _ _ H _ _ _ _ _ _ false y B ltac:(lia) R Z Y (eq_trans E F)) as G.
 assert (L:located p u drv 7) by (unfold located;rewrite B;split;reflexivity).
 rewrite (proj1 (typed _ _ H _ _ _ _ L)) in G.
 rewrite (RobCursor.capture d st next _ _ _ _ _ _ _ H U A L ltac:(lia)).
 unfold word. rewrite G. reflexivity.
Qed.
Import StateNextDepth StateNextWindow StateNextReuse.
Definition seeded st :=
 head st=0 /\ word st 256300=95 /\ depth st=95 /\
 forall j,0<=j<128 -> StateNextArray.data st j=if j<?95 then j+33 else 0.
Theorem on_trace start env s k:
 DutTrace.legal start env s (S k) -> DutTrace.signal (env k) reset_n_id 1 0 ->
 seeded (fst (s (S k))).
Proof.
 intros L R. destruct (ExDivTrace.timing _ _ _ _ L) as [d [H [U [_ X]]]].
 assert (B:ExDivTrace.rst env k=false).
 { unfold ExDivTrace.rst,LoadLogic.flag,word. rewrite (proj2 R). reflexivity. }
 rewrite B in X.
 pose proof (counter _ _ _ 256171 278782 278786 0 586 89 164 584 900 H U X
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as A.
 pose proof (counter _ _ _ 256300 278779 218443 95 384 218 1194 383 776 H U X
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as T.
 unfold ExDivTrace.st in A,T.
 split;[exact A|]. split;[exact T|]. split.
 - unfold depth,head. rewrite A,T. reflexivity.
 - intros j J. exact (value_at _ _ _ _ H U (data_bus _ _ H X) J).
Qed.
Lemma fresh st : seeded st -> forall k, Z.of_nat k < depth st ->
 StateNextArray.data st (address st k)=Z.of_nat k+33.
Proof.
 intros [H [_ [D V]]] k K. unfold address. rewrite H,Z.add_0_l,Z.mod_small by lia.
 rewrite V by lia. rewrite (proj2 (Z.ltb_lt (Z.of_nat k) 95) ltac:(lia)). reflexivity.
Qed.
Theorem unique st: seeded st -> distinct st.
Proof.
 intros S k l _ _ K L D. rewrite (fresh _ S _ K),(fresh _ S _ L).
 intro E. assert (k=l) by lia. contradiction (D (f_equal (address st) H)).
Qed.
End StateNextSeed.
