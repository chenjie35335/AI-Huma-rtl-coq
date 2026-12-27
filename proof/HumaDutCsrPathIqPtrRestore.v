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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter
 HumaDutCsrPathIqSampled HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBUnited HumaDutStateNextRetiredTag HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathFreeClaim.

From Huma Require Import HumaDutGprPermit.

From Huma Require Import HumaDutCsrPathFreeFire HumaDutRobDoneTally HumaDutRobDoneHistory.

From Huma Require Import HumaDutCsrPathIqFillVacated HumaDutCsrPathIqRollGap HumaDutCsrPathIqFault
 HumaDutCsrPathIqRollOrder HumaDutStqFastTypeQBNoKill HumaDutRobDoneSpan.
From Huma Require Import HumaDutCsrPathIqPtrUsed HumaDutCsrPathIqPtrPaid.
Import CsrPathFreeFire CsrPathFreeClaim CsrPathIqOrdered CsrPathIqVersionWriter WbRobRetained
 StqFastTypeQBOrder CsrPathIqPtrUsed CsrPathIqFillVacated CsrPathIqPtrPaid StqFastTypeQBNoKill.
From Huma Require Import HumaDutCsrPathIqPtrLast HumaDutCsrPathIqPtrBridge HumaDutCsrPathIqRingRank
 HumaDutCsrPathIqRingRoll HumaDutCsrPathIqRingSnap HumaDutCsrPathFreePrefix HumaDutCsrPathIqRollExit
 HumaDutCsrPathIqCheckpoint.
Import CsrPathIqPtrLast CsrPathIqPtrBridge CsrPathIqOrdered.
Module CsrPathIqPtrRestore.
Definition prior env (s:nat->IFF) k p m :=
 forall j h y b,(j<=k)%nat -> retired s j h -> writer env s j h y b -> younger y b p m ->
 front (fst(s j)) h=stage (fst(s y)) b.
Lemma count st b:(b<8)%nat -> CsrPathIqRingSnap.upto st b=RobTally.tally (used st) (S b).
Proof.
 intro I. unfold CsrPathIqRingSnap.upto.
 assert (E:forall z,(S b<=z)%nat -> RobTally.tally (CsrPathFreePrefix.counted st b) z=RobTally.tally (used st) (S b)).
 { intros z J. induction J as [|z J K].
   - apply CsrPathIqRingRank.equal. intros a A. unfold CsrPathFreePrefix.counted.
     rewrite (proj2 (Nat.leb_le a b) ltac:(lia)). reflexivity.
   - cbn [RobTally.tally]. rewrite K. unfold CsrPathFreePrefix.counted.
     rewrite (proj2 (Nat.leb_gt z b) ltac:(lia)),Z.add_0_r;reflexivity. }
 apply E;lia.
Qed.
Lemma restored init env s k i p m q:
 DutTrace.legal init env s k -> RobHistory.redirects env s k ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 retired s k i -> writer env s k i p m -> prior env s k p m ->
 (q<p)%nat -> safe env s (S q) p -> quiet s q 8 p m ->
 ExDivTrace.rst env q=true -> flag (fst(s q)) 89879=false -> flag (fst(s q)) 236994=true ->
 front (fst(s k)) i=stage (fst(s(S q))) O.
Proof.
 intros L D N P A W IH Q T Z R F X.
 pose proof (proj1 (CsrPathIqSampled.active _ _ _ _ _ _ _ L D A W)) as Pos.
 assert (U:(0<q)%nat).
 { destruct q;[|lia]. change (MatchDecodeBus.powered (env O)=true) in R.
   rewrite (GprPermit.reset0 _ _ _ _ L) in R. discriminate. }
 pose proof (WbRobRetained.prefix _ _ _ _ (S q) L ltac:(lia)) as Lq.
 pose proof (DutEdge.previous _ _ _ _ Lq) as L0.
 pose proof (StateNextRetiredTag.run _ _ _ _ L0 R) as Pow.
 destruct (CsrPathIqCheckpoint.saved _ _ _ _ Lq ltac:(intros x a A0;apply N;lia)
   ltac:(intros x A0;apply P;lia) U Pow X) as (a&b&d&y&Br&Sa&Save).
 destruct (CsrPathIqRingRoll.survives _ _ _ _ _ _ _ q L D A W Q T) as (v&V&C&G).
 destruct (CsrPathIqRollExit.before _ _ _ _ _ _ _ _ _ _ L D A Br Pow F X V C G)
   as (j&r&E0&Case&B).
 assert (K:(j<=k)%nat) by lia.
 pose proof (CsrPathIqRollExit.paid init env s q a b j r k L K ltac:(lia) E0 Br X B) as J0.
 pose proof (WbRobRetained.prefix _ _ _ _ j L K) as Lj.
 pose proof (CsrPathIqRollOrder.sampled _ _ _ _ _ _ _ _ _ Lj B Sa) as Wr.
 pose proof (bound _ _ _ _ _ Lj E0) as I.
 assert (Bridge:front (fst(s j)) (S r)=front (fst(s k)) i).
 { eapply gap;[exact L|exact D|exact A|exact W|exact Z|lia|lia|lia|exact T|].
   intros v' l x c K' J E M. left. exact (CsrPathIqRollOrder.after init env s q a b j r v' l x c
    (WbRobRetained.prefix _ _ _ _ v' L ltac:(lia)) ltac:(intros z T0;apply D;lia)
    J0 ltac:(unfold younger;lia) E0 E X Br B M). }
 assert (Eq:alloc (fst(s j)) r=used (fst(s y)) b).
 { destruct (alloc (fst(s j)) r) eqn:Al.
   - destruct (fresh _ _ _ _ _ Lj (proj1 E0) I Al) as (y'&b'&Wr'&X').
     destruct (CsrPathIqRollGap.unique _ _ _ _ _ _ _ _ _ Lj Wr' Wr) as [-> ->]. symmetry;assumption.
   - destruct (used (fst(s y)) b) eqn:Us;[|reflexivity].
     destruct (Frame.at_edge _ _ _ _ Lj) as [w Wj].
     assert (U0:flag (fst(s j)) 89879=false \/ (S r<RobSpan.count (fst(s j)))%nat).
     { destruct Case as [[_ Nil]|[-> M]];[left;exact Nil|right;destruct A;lia]. }
     destruct (CsrPathIqFault.clean _ _ Wj r (proj2 E0) U0) as [IRQ No].
     rewrite (paid _ _ _ _ _ _ _ _ _ Lj E0 B Sa Us IRQ No) in Al;discriminate. }
 pose proof (lane _ _ _ _ _ _ Wr) as Ib. pose proof (proj1 Save) as Y.
 rewrite <-Bridge,(advance _ _ _ _ (IH j r y b K E0 Wr ltac:(left;lia)) Eq).
 unfold stage. rewrite (CsrPathIqRingSnap.restore _ _ _ _ _ _ Lq R F X Ib Save), (count _ _ Ib),
   Z.add_0_r,Z.mod_mod;[reflexivity|lia].
Qed.
End CsrPathIqPtrRestore.
