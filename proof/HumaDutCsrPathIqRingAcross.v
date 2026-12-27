From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutExDivTrace.

From Huma Require Import HumaDutStateNextReusedTag HumaDutStateNextWindow.

From Huma Require Import HumaDutStateNextPushIndex.
From Huma Require Import HumaDutCsrPathFreeFire HumaDutRobDoneTally HumaDutStateNextPushSpan
 HumaDutStateNextDepth HumaDutStateNextPool.
From Huma Require Import HumaDutCsrPathFreePrefix HumaDutCsrPathFreeSnapshot
 HumaDutCsrPathIqVersionRestore.
From Huma Require Import HumaDutCsrPathIqRingSlot HumaDutCsrPathIqRingSnap HumaDutCsrPathIqRingRank HumaDutStateNextReusedTag.
Module CsrPathIqRingAcross.
Import StateNextWindow StateNextDepth StateNextPushSpan CsrPathIqRingSnap CsrPathIqRingSlot.
Definition stays env (s:nat->IFF) a p t :=
 forall x,(p<=x<t)%nat -> ExDivTrace.rst env x=true /\ flag (fst(s x)) (StateNextPool.enable a)=false.
Lemma distance_le init env s a p t : DutTrace.legal init env s t -> (p<=t)%nat -> 0<=a<128 ->
 stays env s a p t -> distance (fst(s t)) a<=distance (fst(s p)) a.
Proof.
 induction t as [|t IH];intros L P A F.
 - replace p with O by lia. lia.
 - destruct (Nat.eq_dec p (S t)) as [->|K];[lia|].
   destruct (F t ltac:(lia)) as [R X].
   rewrite (tail_shift _ _ _ _ L R a A X).
   specialize (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) A ltac:(intros x B;apply F;lia)).
   pose proof (proj1 (RobTally.range (StateNextPushIndex.frees (fst(s t))) 8)).
   unfold StateNextPushIndex.rank. lia.
Qed.
Lemma forward st next a off:
 0<=off<=depth st -> depth st+distance st a<128+off -> distance next a<=distance st a ->
 head next=(head st+off) mod 128 -> hidden next a.
Proof.
 intros B C D E. unfold hidden,depth,distance in *. rewrite E.
 set (x:=word st 256300) in *. set (y:=word next 256300) in *. set (b:=head st) in *.
 pose proof (Z.div_mod (b+off) 128 ltac:(lia)).
 pose proof (Z.div_mod (y-(b+off) mod 128) 128 ltac:(lia)).
 pose proof (Z.div_mod (x-b) 128 ltac:(lia)).
 pose proof (Z.div_mod (a-x) 128 ltac:(lia)).
 pose proof (Z.div_mod (a-y) 128 ltac:(lia)).
 pose proof (Z.mod_pos_bound (y-(b+off) mod 128) 128 ltac:(lia)). lia.
Qed.
Lemma amount d st b :observed d st -> 0<=upto st b<=depth st.
Proof.
 intro H. split;[apply RobTally.range|].
 exact (Z.le_trans _ _ _ (CsrPathFreeSnapshot.less st b 8) (CsrPathFreeFire.bounded _ _ H)).
Qed.
Lemma covers st b m:(m<=b<8)%nat -> RobTally.tally (CsrPathFreeFire.used st) (S m)<=upto st b.
Proof.
 intro B. unfold upto. rewrite (CsrPathIqRingRank.equal _ (CsrPathFreePrefix.counted st b) (S m)).
 - apply StateNextReusedTag.mono;lia.
 - intros j J. unfold CsrPathFreePrefix.counted. rewrite (proj2 (Nat.leb_le j b) ltac:(lia)). reflexivity.
Qed.
Lemma saved init env s p q b a :
 DutTrace.legal init env s (S q) -> (p<=q)%nat -> 0<=a<128 -> stays env s a p (S q) ->
 flag (fst(s q)) 89879=false -> flag (fst(s q)) 236994=true -> (b<8)%nat ->
 CsrPathIqVersionRestore.saved env s q p (7-b)%nat ->
 depth (fst(s p))+distance (fst(s p)) a<128+upto (fst(s p)) b -> hidden (fst(s(S q))) a.
Proof.
 intros L J A F Y X B V G.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 exact (forward _ _ _ _ (amount _ _ _ H) G (distance_le _ _ _ a p _ L ltac:(lia) A F)
   (CsrPathIqRingSnap.restore _ _ _ _ _ _ L (proj1 (F q ltac:(lia))) Y X B V)).
Qed.
End CsrPathIqRingAcross.
