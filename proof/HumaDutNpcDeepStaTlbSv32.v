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

From Huma Require Import HumaDutTrace HumaDutExLoadMux HumaDutStq HumaDutStqStaBare
 HumaDutStqStaRequest HumaDutStqStaResult.
Import StqStaRequest StqStaBare.

From Huma Require Import HumaDutNpcDeepStaTlbMode HumaDutReclaim.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbThreshold.
Import NpcDeepStaTlbThreshold.

From Huma Require Import HumaDutNpcDeepStaTlbPack HumaDutNpcDeepStaTlbLane.
Import NpcDeepStaTlbPack.

From Huma Require Import HumaDutNpcDeepStaTlbReply HumaDutNpcDeepStaTlbPort HumaDutNpcDeepStaTlbWalk.
Import NpcDeepStaTlbLane NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbWalkPort HumaDutNpcDeepStaTlbHits HumaDutPtwNextAccess HumaDutStqStaMode
 HumaDutMatchDiagTrace HumaDutStatusBits.
Module NpcDeepStaTlbSv32.
Definition xlat i:=if Nat.eqb i 0 then 92667 else if Nat.eqb i 1 then 93208 else 93932.
Definition level st i:=if cached st i then bitSlice (word st (xlat i)) 28 29=?1 else flag st 271553.
Definition page st i:=if cached st i then bitSlice (word st (xlat i)) 8 28 else bitSlice (word st 271552) 0 20.
Definition translate st i v:=
 if StqStaMode.direct st then v else
 if cached st i then mapPA (level st i) v (word st (xlat i)) 8
 else mapPA (level st i) v (word st 271552) 0.
Lemma mode st:NpcDeepStaTlbMode.direct st=StqStaMode.direct st.
Proof.
 unfold NpcDeepStaTlbMode.direct,StqStaMode.direct,StqStaMode.effective.
 rewrite <- (Reclaim.extract _ 31 ltac:(lia)).
 unfold HumaDutPtwNextAccess.PtwAccess.effective. rewrite <- (Reclaim.extract _ 17 ltac:(lia)). reflexivity.
Qed.
Lemma pieces i:(i<3)%nat ->
 let a:=path_at i in
 let v:=Stq.id (request (tr a)) in
 let p:=NpcDeepStaTlbHits.source i in
 let t:=NpcDeepStaTlbWalk.source i in
 (id (va p)=v /\ id (pageReg p)=xlat i /\ offset_ p=8 /\
 NpcDeepStaTlbThreshold.level p=Tap (xlat i) 29 (Some 28) (ReadZero.page (pageReg p)) (idx (pageReg p))) /\
 (id (va t)=v /\ id (pageReg t)=271552 /\ offset_ t=0 /\
 NpcDeepStaTlbThreshold.level t=Tap 271553 1 None 874 301).
Proof. destruct i as [|[|[|i]]];intro I;try lia;repeat split;reflexivity. Qed.
Lemma computed d st i v:observed d st -> routed d st -> (i<3)%nat ->
 NpcDeepStaTlbMode.valid st (path_at i) ->
 word st (Stq.id (request (tr (path_at i))))=v ->
 (if NpcDeepStaTlbMode.direct st then v else NpcDeepStaTlbReply.selected st i)=translate st i v.
Proof.
 intros H U I V X. unfold translate,level. rewrite <-mode.
 destruct (NpcDeepStaTlbMode.direct st) eqn:M;[reflexivity|].
 rewrite (chosen _ _ _ H U I V M). destruct (pieces _ I) as [(A&B&C&D) (E&F&G&J)].
 destruct (cached st i) eqn:T.
 - unfold hit_address,pa,large. rewrite A,B,C,D,X. reflexivity.
 - rewrite (NpcDeepStaTlbWalkPort.computed _ _ _ H U I V M T).
   unfold pa,large. rewrite E,F,G,J,X. reflexivity.
Qed.
Theorem returned init env s k q p:DutTrace.legal init env s k ->
 StqStaResult.returned env s k q=Some p ->
 exists i,(i<3)%nat /\ StqStaResult.grant (fst(s k)) q=Some (path_at i) /\
 NpcDeepStaTlbMode.valid (fst(s k)) (path_at i) /\
 p=translate (fst(s k)) i (request_at env s k (path_at i)).
Proof.
 intros L V. destruct (NpcDeepStaTlbReply.returned _ _ _ _ _ _ L V) as (i&I&A&B&C).
 exists i. split;[exact I|]. split;[exact A|]. split;[exact B|].
 destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. rewrite C.
 apply (computed _ _ _ _ H U I B). apply (StqStaRequest.on_trace _ _ _ _ _ L).
 destruct StqStaRequest.checked as (_&_&_&_&_&_&R&T&W).
 destruct (NpcDeepStaTlbReply.member _ I) as [->|[->| ->]];assumption.
Qed.
Lemma page_offset st i v:
 bitSlice (translate st i v) 0 12=bitSlice v 0 12.
Proof.
 apply Z.bits_inj'. intros n N. change (Z.testbit (bitSlice (translate st i v) 0 (0+12)) n=Z.testbit (bitSlice v 0 (0+12)) n).
 rewrite !MatchDiagTrace.slice_bits by lia. destruct (n<?0);[reflexivity|].
 destruct (12<=?n) eqn:P;[reflexivity|]. apply Z.leb_gt in P.
 unfold translate,mapPA. destruct (StqStaMode.direct st);[reflexivity|].
 destruct (cached st i),(level st i);rewrite StatusBits.part_bit by lia;
 first [rewrite (proj2 (Z.ltb_lt (n+0) 22) ltac:(lia));reflexivity|
        rewrite (proj2 (Z.ltb_lt (n+0) 12) ltac:(lia));reflexivity].
Qed.
End NpcDeepStaTlbSv32.
