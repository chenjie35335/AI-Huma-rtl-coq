From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchExtract HumaDutMatchTree
 HumaDutMatchFtqLogic HumaDutStqWrite.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutGprIqLayout.
From Huma Require Import HumaDutGprIqStage.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutStqFastTypeQBHeldIntTagFf HumaDutStqFastTypeQBClear.
From Huma Require Import HumaDutStqFastTypeQBHeldIntTagBits HumaDutNpcDeepLdIqTagBits.
Module StqFastTypeQBHeldIntTagStep.
Import MatchTree MatchExtract GprIqLayout GprIqStage StqFastTypeQBHeldIntTagFf.
Definition serial x:=cut x 70 5.
Definition contains x k:=Z.testbit (cut x 38 32) k.
Definition take st i:=if GprIqStage.active st i then word st (id (fresh i)) else held st i.
Theorem step init env s j i k :
 DutTrace.legal init env s (S j) -> (i<64)%nat -> 0<=k<32 ->
 let st:=fst (s j) in MatchDecodeBus.powered (env j)=true ->
 let next:=held (fst(s(S j))) i in
 serial next=serial (take st i) /\
 contains next k=(contains (take st i) k && negb (StqFastTypeQBClear.cleared st k)).
Proof.
 intros L I K st R next.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H B]].
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (verified _ I) as (T & W & D & F & V).
 pose proof (MatchDecodeBus.mask d st _ _ _ 165 _ _ _ H B F ltac:(lia)
   (evaluate _ _ _ H V)) as A.
 destruct (fields _ I) as [Good Width].
 pose proof (evaluate _ _ _ H Good) as Old. rewrite Width in Old.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ H _ _ _ T) (PhysicalPc.get d st H _ _ _ _ W) Old)) as M.
 change (word st (id (source (cell i)))=take st i) in M.
 rewrite R in A. unfold serial,contains,next.
 pose proof (sampled _ _ _ _ Label J U I) as P. pose proof (sampled _ _ _ _ Mask J U I) as Q.
 cbn [start width] in P,Q. fold st in P,Q,A. rewrite P,Q,A.
 rewrite (extract _ _ 70 5 (id (source (cell i))) 70 V ltac:(lia) ltac:(lia)
   ltac:(change (70+5<=165);lia) eq_refl). fold st. rewrite M.
 split;[reflexivity|].
 rewrite (extract _ _ 38 32 (id (flags32 (cell i))) 0 V ltac:(lia) ltac:(lia)
   ltac:(change (38+32<=165);lia) eq_refl).
 pose proof (StqFastTypeQBHeldIntTagBits.pins _ I) as G.
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ G))) as Bound.
 fold st in Bound. unfold cut at 1. rewrite StqWrite.cut_zero,(Z.mod_small _ _ Bound) by lia.
 rewrite <- M.
 refine (NpcDeepLdIqTagBits.masked _ _ H (StqFastTypeQBHeldIntTagBits.deps i) _ k _ G K).
 split;[exact (width_of _ _ _ D)|]. change (0<=38 /\ 38+32<=165 /\ 165<2^32);lia.
Qed.
End StqFastTypeQBHeldIntTagStep.
