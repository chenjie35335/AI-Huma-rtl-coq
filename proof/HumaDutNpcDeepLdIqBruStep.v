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
 HumaDutMatchFtqLogic.

From Huma Require Import HumaDutNpcDeepIqLayout.
From Huma Require Import HumaDutNpcDeepIqStage.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutNpcDeepTagStep HumaDutNpcDeepLdIqBruFf.
Module NpcDeepLdIqBruStep.
Import MatchTree MatchExtract NpcDeepIqLayout NpcDeepIqStage NpcDeepLdIqBruFf NpcDeepTagStep.
Theorem step init env s j i :
 DutTrace.legal init env s (S j) -> (i<32)%nat ->
 let st:=fst (s j) in MatchDecodeBus.powered (env j)=true ->
 cut (held (fst(s(S j))) i) 126 1=cut (take st i) 126 1.
Proof.
 intros L I st R.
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

 rewrite R in A.
 pose proof (sampled _ _ _ _ Permit J U I) as P. cbn [start width] in P. fold st in P,A.
 rewrite P,A,(extract _ _ 126 1 (id (source (cell i))) 126 V ltac:(lia) ltac:(lia)
   ltac:(change (126+1<=165);lia) eq_refl). fold st. rewrite M. reflexivity.
Qed.
End NpcDeepLdIqBruStep.
