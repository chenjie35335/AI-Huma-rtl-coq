From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutNpcDeepLoadTlbOne HumaDutNpcDeepLoadTlbRows HumaDutNpcDeepLoadTlbMerge
 HumaDutNpcDeepLoadTlbChannel HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbLane
 HumaDutNpcDeepLoadTlbSv32 HumaDutPtwNextDport HumaDutPtwNext.

From Huma Require Import HumaDutNpcDeepLoadTlbHitWay HumaDutNpcDeepStaTlbMode HumaDutPtwNextDCache
 HumaDutPtwNextDCacheRows HumaDutPtwNextDLayout.
Module NpcDeepLoadTlbCache.
Import NpcDeepLoadTlbOne NpcDeepLoadTlbChannel NpcDeepLoadTlbLane NpcDeepLoadTlbMerge NpcDeepLoadTlbRows.
Lemma list_at i:(i<4)%nat -> exists xs, In (channel i,out i,xs) PtwDCacheRows.table /\
 map PtwDCache.n xs=rev PtwDLayout.ways.
Proof.
 intro I. exists (snd (nth (i) PtwDCacheRows.table (channel i,out i,[]))).
 assert (A:In (nth (i) PtwDCacheRows.table (channel i,out i,[])) PtwDCacheRows.table).
 { apply nth_In. change (i<7)%nat. lia. }
 destruct i as [|[|[|[|i]]]];try lia;split;[exact A|vm_compute;reflexivity|exact A|vm_compute;reflexivity|exact A|vm_compute;reflexivity|exact A|vm_compute;reflexivity].
Qed.
Lemma at_way d st i q xs:observed d st -> (i<4)%nat ->
 0<=q<64 -> chosen st i q=true -> In q (map PtwDCache.n xs) ->
 (forall p,In p (map PtwDCache.n xs) -> 0<=p<64) ->
 PtwDCache.selected st (out i) xs=Some q.
Proof.
 intros H I Q C. induction xs as [|a xs IH];[contradiction|].
 intros M B. cbn [map In] in M. pose proof (B _ (or_introl eq_refl)) as P.
 cbn [PtwDCache.selected]. change ((if chosen st i (PtwDCache.n a) then Some (PtwDCache.n a) else PtwDCache.selected st (out i) xs)=Some q).
 rewrite (only _ _ H _ I _ Q C _ P). destruct (q=?PtwDCache.n a) eqn:X.
 - now apply Z.eqb_eq in X;rewrite X.
 - apply IH;[destruct M;[apply Z.eqb_neq in X;congruence|assumption]|intros;apply B;now right].
Qed.
Theorem table_hit d st i:observed d st -> routed d st -> (i<4)%nat ->
 NpcDeepLoadTlbLane.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false ->
 NpcDeepLoadTlbPort.cached st i=true -> flag st (id(PtwDport.bypass(channel i)))=false ->
 exists q,0<=q<64 /\ chosen st i q=true /\
 bitSlice (word st (NpcDeepLoadTlbSv32.xlat i)) 28 29=word st (tag q) /\
 bitSlice (word st (NpcDeepLoadTlbSv32.xlat i)) 8 28=word st (tag q+2) /\
 record st i=PtwDLayout.read st q.
Proof.
 intros H U I V M K B. destruct (links _ I) as (T&_&_&_&A&F&D).
 rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ D
    (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))) in B.
 pose proof (proj1 (orb_false_iff _ _) B) as [R _].
 destruct (NpcDeepLoadTlbHitWay.exists_way _ _ _ H I K R) as (X&q&Q&C).
 exists q. split;[exact Q|]. split;[exact C|]. rewrite X.
 destruct (fields _ _ _ _ H I Q C) as [Y Z0]. split;[exact Y|]. split;[exact Z0|].
 destruct (list_at _ I) as (xs&W&L).
 assert (E:PtwDCache.selected st (out i) xs=Some q).
 { apply (at_way _ _ _ _ _ H I Q C).
   - rewrite L,<-in_rev. unfold PtwDLayout.ways. apply in_map_iff. exists (Z.to_nat q).
     split;[lia|apply in_seq;lia].
   - intros p J. rewrite L,<-in_rev in J. unfold PtwDLayout.ways in J.
     apply in_map_iff in J as (a&<-&G). apply in_seq in G;lia. }
 pose proof (enabled _ _ _ H I V M) as Z1.
 assert (P:flag st (id(PtwDport.bypass(channel i)))=false).
 { rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ D
    (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))). exact B. }
 unfold record. rewrite (PtwDport.drive _ _ _ H U T Z1). unfold PtwDport.payload.
 rewrite P,(PtwDCache.lookup _ _ H U _ _ _ T (PtwDCacheRows.verified _ _ _ W) Z1 P),E. reflexivity.
Qed.
End NpcDeepLoadTlbCache.
