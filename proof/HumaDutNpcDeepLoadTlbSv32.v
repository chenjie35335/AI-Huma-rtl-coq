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

From Huma Require Import HumaDutNpcDeepLoadTlbPack HumaDutNpcDeepLoadTlbLane.
Import NpcDeepLoadTlbPack.

From Huma Require Import HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbWalk.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

From Huma Require Import HumaDutNpcDeepLoadTlbWalkPort HumaDutNpcDeepLoadTlbHits HumaDutPtwNextAccess HumaDutStqStaMode
 HumaDutMatchDiagTrace HumaDutStatusBits.
From Huma Require Import HumaDutPipelineLoadPaMode HumaDutNpcDeepLoadTlbBits.
Module NpcDeepLoadTlbSv32.
Definition xlat i:=if Nat.eqb i 0 then 90504 else if Nat.eqb i 1 then 91051 else if Nat.eqb i 2 then 91597 else 92125.
Definition level st i:=if cached st i then bitSlice (word st (xlat i)) 28 29=?1 else flag st 271553.
Definition page st i:=if cached st i then bitSlice (word st (xlat i)) 8 28 else bitSlice (word st 271552) 0 20.
Definition translate st i v:=
 if StqStaMode.direct st then v else
 if cached st i then mapPA (level st i) v (word st (xlat i)) 8
 else mapPA (level st i) v (word st 271552) 0.
Import NpcDeepLoadTlbBits.
Lemma mode st:NpcDeepStaTlbMode.direct st=StqStaMode.direct st.
Proof.
 unfold NpcDeepStaTlbMode.direct,StqStaMode.direct,StqStaMode.effective.
 rewrite <- (Reclaim.extract _ 31 ltac:(lia)).
 unfold HumaDutPtwNextAccess.PtwAccess.effective. rewrite <- (Reclaim.extract _ 17 ltac:(lia)). reflexivity.
Qed.
Lemma pieces st i:(i<4)%nat ->
 let a:=path_at i in
 let p:=NpcDeepLoadTlbHits.source i in
 let t:=NpcDeepLoadTlbWalk.source i in
 (virtual st p=PipelineLoadPaMode.virt st a /\ id (pageReg p)=xlat i /\ offset_ p=8 /\
 NpcDeepStaTlbThreshold.level p=Tap (xlat i) 29 (Some 28) (ReadZero.page (pageReg p)) (idx (pageReg p))) /\
 (virtual st t=PipelineLoadPaMode.virt st a /\ id (pageReg t)=271552 /\ offset_ t=0 /\
 NpcDeepStaTlbThreshold.level t=Tap 271553 1 None 874 301).
Proof. destruct i as [|[|[|[|i]]]];intro I;try lia;repeat split;reflexivity. Qed.
Lemma computed d st i v:observed d st -> routed d st -> (i<4)%nat ->
 NpcDeepLoadTlbLane.valid st (path_at i) ->
 PipelineLoadPaMode.virt st (path_at i)=v ->
 (if NpcDeepStaTlbMode.direct st then v else NpcDeepLoadTlbReply.selected st i)=translate st i v.
Proof.
 intros H U I V X. unfold translate,level. rewrite <-mode.
 destruct (NpcDeepStaTlbMode.direct st) eqn:M;[reflexivity|].
 rewrite (chosen _ _ _ H U I V M). destruct (pieces st _ I) as [(A&B&C&D) (E&F&G&J)].
 destruct (cached st i) eqn:T.
 - unfold hit_address,pa,large. rewrite A,B,C,D,X. reflexivity.
 - rewrite (NpcDeepLoadTlbWalkPort.computed _ _ _ H U I V M T).
   unfold pa,large. rewrite E,F,G,J,X. reflexivity.
Qed.
End NpcDeepLoadTlbSv32.
