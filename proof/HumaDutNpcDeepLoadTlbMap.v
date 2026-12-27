From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepLoadTlbSv32 HumaDutNpcDeepLoadTlbPack HumaDutNpcDeepLoadTlbPort
 HumaDutStqStaMode HumaDutWalkNext HumaDutPipelineStorePhysical HumaDutPtwNextRefFault.
Import NpcDeepLoadTlbSv32 NpcDeepLoadTlbPort.

Module NpcDeepLoadTlbMap.
Definition pte st n:=if cached st n then word st (xlat n) else word st 271552.
Definition lo st n:=if cached st n then 8 else 0.
Definition upper st n:=bitSlice (pte st n) (lo st n+10) (lo st n+20).
Definition root old i:=bitSlice (WalkNext.data old i) 65 97.
Definition child old i:=bitSlice (WalkNext.data old i) 0 32.
Definition leaf old i st n:=
 if PtwRefFault.table (root old i) then
   level st n=false /\ page st n=bitSlice (child old i) 10 30
 else level st n=true /\ upper st n=bitSlice (root old i) 20 30.
Definition aligned old i st n:=
 StqStaMode.direct st=StqStaMode.direct old /\
 (StqStaMode.direct old=false -> leaf old i st n).
Lemma cut_low x y w n:0<n -> parts x y w n=parts x (bitSlice y 0 n) w n.
Proof.
 intro N. unfold parts. rewrite bitSlice_alt by lia. unfold bitSlice'.
 replace (n-0) with n by lia. rewrite Z.div_1_r,Zmod_mod. reflexivity.
Qed.
Lemma match_pa old i st n v:aligned old i st n ->
 translate st n v=PipelineStorePhysical.compose old i v.
Proof.
 intros [B E]. unfold translate,PipelineStorePhysical.compose. rewrite B.
 destruct (StqStaMode.direct old) eqn:G;[reflexivity|]. specialize (E eq_refl).
 fold (root old i) (child old i). unfold leaf in E.
 unfold NpcDeepLoadTlbPack.mapPA.
 destruct (PtwRefFault.table (root old i));destruct E as [A C];rewrite A,<-C.
 - unfold page. destruct (cached st n);apply cut_low;lia.
 - unfold upper,pte,lo. destruct (cached st n);apply cut_low;lia.
Qed.
End NpcDeepLoadTlbMap.
