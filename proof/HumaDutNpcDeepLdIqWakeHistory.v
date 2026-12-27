From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree.

From Huma Require Import HumaDutGprOpIqPacket HumaDutGprOpIqRoute.

From Huma Require Import HumaDutCsrPathIqSrcFf.
From Huma Require Import HumaDutCsrPathIqSrc HumaDutGprIqGrant HumaDutNpcDeepLdIqWakeBus.
From Huma Require Import HumaDutNpcDeepLdIqWake HumaDutNpcDeepLdIqWakeAsk HumaDutNpcDeepLdIqWakeMask HumaDutGprOpIqTree HumaDutReclaim HumaDutStqFastTypeQBWakeCompact.
Module NpcDeepLdIqWakeHistory.
Import WbRobRetained MatchTree MatchExtract CsrPathIqSrcFf NpcDeepLdIqWakeBus NpcDeepLdIqWakeAsk.
Definition blocked (b:bool) m:=if b then StqFastTypeQBWakeCompact.busy m else nth m [222690;222714;222748;222790;222845;222909;222982;223066] 0.
Lemma position b m : (m<8)%nat ->
 seek (GprOpIqTree.bus m) (busy b) 1=Some (blocked b m,0) /\
 located 570 (599+3*m+if b then 1 else 0) (blocked b m) 1.
Proof. do 8 (destruct m;[destruct b;intro;vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition en (b:bool):=if b then 124 else 125.
Definition tagoff:=NpcDeepLdIqWake.tagoff.
Definition accepted (s:nat->IFF) t m j b a:=
 flag (fst(s(S t))) (blocked b m)=false \/
 exists q,(S t<=q<j)%nat /\ awakened (fst(s q)) a=true.
Theorem issued init env s t m j k b :
 DutTrace.legal init env s j -> (m<8)%nat ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqGrant.route s t m j k ->
 cut (word (fst(s j)) k) (en b) 1=1 ->
 accepted s t m j b (cut (word (fst(s j)) k) (tagoff b) 7).
Proof.
 intros L M R G V.
 destruct (NpcDeepLdIqWake.launch init env s t m j k b L R G) as [(i&p&I&O&X&Y)|(q&Q&A)].
 2:{ right. exists q. split;[lia|exact A]. }
 assert (J:(S t<j)%nat) by (destruct G as (?&?&?&[T _]&_);lia).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 pose proof (NpcDeepLdIqWakeMask.chosen _ _ _ _ _ H I (proj1 O) X Y) as W.
 pose proof (ask b _ _ _ H (proj1 O) W) as B. cbv zeta in B.
 rewrite (port _ _ (proj1 O)),(GprOpIqRoute.forwarded _ _ H _ _ M O) in B.
 destruct (CsrPathIqSrc.traced _ _ _ _ _ _ _ L R (GprIqGrant.select _ _ _ _ _ _ _ L G)) as (l&U&C).
 rewrite (GprOpIqRoute.forwarded _ _ H _ _ M U) in C.
 assert (A:cut (word (fst(s j)) k) (tagoff b) 7=cut (contents (fst(s(S t))) (GprOpIqTree.bus m)) (NpcDeepLdIqWakeAsk.tagoff b) 7).
 { destruct b;[eapply eq_trans;[exact (C Tag2)|]|eapply eq_trans;[exact (C Tag1)|]];apply GprOpIqPacket.high;cbn [start CsrPathIqSrcFf.width];lia. }
 assert (P:cut (word (fst(s j)) k) (en b) 1=cut (contents (fst(s(S t))) (GprOpIqTree.bus m)) (valid b) 1).
 { destruct b;[eapply eq_trans;[exact (C En2)|]|eapply eq_trans;[exact (C En1)|]];apply GprOpIqPacket.high;cbn [start CsrPathIqSrcFf.width];lia. }
 assert (D:0<=valid b /\ 0<=busy b /\ busy b+1<=168) by (destruct b;cbn [valid busy];lia).
 rewrite <- Reclaim.extract in B by lia.
 specialize (B (proj2 (Z.eqb_eq _ _) (eq_trans (eq_sym P) V))).
 destruct B as [B|B].
 - left. destruct (position b m M) as [S0 K].
   pose proof (GprOpIqTree.well_bus _ M) as F.
   pose proof (proj1 (GprOpIqTree.wires _ M)) as E.
   pose proof (MatchExtract.full _ _ _ (busy b) 1 _ H F ltac:(lia) ltac:(lia) ltac:(lia) S0 (proj1 (PhysicalPc.get _ _ H _ _ _ _ K))) as Z.
   rewrite <- Reclaim.extract in B by lia. unfold flag. rewrite <-Z. exact B.
 - right. exists (S t). split;[lia|]. rewrite A. exact B.
Qed.
End NpcDeepLdIqWakeHistory.
