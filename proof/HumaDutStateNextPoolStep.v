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
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutStateNextSeed.
From Huma Require Import HumaDutStateNextPool HumaDutSelect HumaDutStqWrite.
Module StateNextPoolStep.
Import Frame NativeStore Bus MatchTree MatchExtract StateNextSeedRows StateNextPool.
Local Opaque tree8 fields pages get.
Lemma lines j : 0<=j<128 ->
 proper 1 (en j) /\ proper 7 (tag j) /\
 seek tree8 (j*7) 7=Some (dest j,0) /\
 row_at cells 427 (562+Z.to_nat j) = Some (assignment (dest j) 7 (written j)).
Proof.
 intro J. pose proof (proj1 (forallb_forall _ _) cert (Z.to_nat j) ltac:(apply in_seq;lia)) as Z.
 unfold verify in Z. rewrite Z2Nat.id in Z by lia.
 apply andb_true_iff in Z as [A Z]. apply andb_true_iff in A as [A B].
 split;[exact (MatchExtract.valid _ _ _ A)|]. split;[exact (MatchExtract.valid _ _ _ B)|].
 destruct (seek tree8 (j*7) 7) as [[a []]|];[|discriminate|discriminate|discriminate].
 destruct (get (pages ps) 427 (562+Z.to_nat j)) as [[k w [] [r|] y]|] eqn:D;[discriminate|discriminate|discriminate| |discriminate].
 rewrite !andb_true_iff,!Z.eqb_eq in Z. destruct Z as [[[-> ->] ->] X].
 apply ExDivShape.same_ok in X. subst y. split;[reflexivity|exact (MatchExtract.lookup _ _ _ _ D)].
Qed.
Definition slot_value st j := if LoadLogic.flag st (enable j) then word st (update j) else StateNextArray.data st j.
Lemma extract d st j: observed d st -> 0<=j<128 ->
 cut (contents st tree8) (j*7) 7=slot_value st j.
Proof.
 intros H J. destruct (lines j J) as [A [B [S E]]].
 pose proof (LoadLogic.tap_bit d st H _ _ _ (proj1 A)) as X.
 pose proof (good_tap d st H 7 _ ltac:(lia) B) as [Y V].
 pose proof (good_tap d st H 7 _ ltac:(lia) (proj2 (StateNextArray.fields _ J))) as [W Q].
 change (PhysicalGuard.read d st (enable j) (LoadLogic.flag st (enable j))) in X.
 change (ev d st (node (update j))=value 7 (word st (update j))) in V.
 change (ev d st (node (StateNextArray.entry j))=value 7 (StateNextArray.data st j)) in Q.
 assert (F:0<=slot_value st j<2^7).
 { unfold slot_value. destruct (LoadLogic.flag _ _);[exact Y|exact W]. }
 assert (R:rd d st (dest j)=value 7 (slot_value st j)).
 { apply (compute _ _ H _ _ _ _ _ _ E). apply Pack.resize_same;[lia|exact F|].
   unfold written,ev,node in *. cbn [evalExpr] in *. unfold PhysicalGuard.read in X.
   rewrite X,V,Q. unfold slot_value. destruct (LoadLogic.flag _ _);reflexivity. }
 rewrite Frame.read_eq in R by exact (proj1 (Frame.lookup _ _ H _ _ _ E)).
 assert (D:word st (dest j)=slot_value st j) by (unfold word;rewrite R;reflexivity).
 rewrite <-D. refine (full d st tree8 (j*7) 7 (dest j) H layout ltac:(lia) ltac:(lia) _ S _).
 - rewrite width;lia.
 - rewrite D. exact F.
Qed.
Lemma capture d st next j : observed d st -> DutEdge.updates d st next ->
 0<=j<128 -> StateNextArray.data next j=cut (word st 278783) (j*7) 7.
Proof.
 intros H U J. pose proof (proj1 (forallb_forall _ _) StateNextSeedRows.checked (Z.to_nat j) ltac:(apply in_seq;lia)) as B.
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
 reflexivity.
Qed.
Lemma bus d st b: observed d st -> PhysicalGuard.read d st 2 b ->
 word st 278783=if b then contents st tree8 else seed.
Proof.
 intros H R. pose proof (MatchTree.evaluate d st tree8 H layout) as A.
 rewrite width,encoding in A. destruct A as [B E].
 pose proof (RobHead.g _ _ H _ _ _ _ _ _ b _ source ltac:(lia) R small B E) as X.
 rewrite Frame.read_eq in X by exact (proj1 (Frame.lookup _ _ H _ _ _ source)).
 unfold word. rewrite X. reflexivity.
Qed.
Theorem on_trace start env s j a :
 DutTrace.legal start env s (S j) -> 0<=a<128 ->
 StateNextArray.data (fst (s (S j))) a=
 if ExDivTrace.rst env j then slot_value (fst (s j)) a else if a<?95 then a+33 else 0.
Proof.
 intros L A. destruct (ExDivTrace.timing _ _ _ _ L) as [d [H [U [_ R]]]].
 unfold ExDivTrace.st in *.
 destruct (ExDivTrace.rst env j) eqn:B.
 - rewrite (capture _ _ _ _ H U A),(bus _ _ true H R). exact (extract _ _ _ H A).
 - exact (StateNextSeed.value_at _ _ _ _ H U (bus _ _ false H R) A).
Qed.
End StateNextPoolStep.
