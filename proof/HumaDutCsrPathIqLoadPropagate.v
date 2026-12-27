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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaNative HumaDutSelect HumaDutBus HumaDutStq HumaDutStqPack HumaDutStqUpdate HumaDutStqWrite
 HumaDutPack HumaDutEdge HumaDutInput HumaDutLdOwnerRead HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgCheck HumaDutExLoadAgPins HumaDutExLoadAgUpdate HumaDutExLoadArray HumaDutLoadAddress.
Import Select ReadZero Bus Stq StqPack StqUpdate StqWrite Pack LoadLogic LdOwnerRead LdOwnerPins LdOwnerUpdate
 ExLoadAgCheck ExLoadAgPins ExLoadAgUpdate.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutCsrPathIqLoadTag HumaDutNpcDeepLdWindow.
Import CsrPathIqLoadTag NpcDeepLdWindow.
From Huma Require Import HumaDutExLoadAgHistory HumaDutLdOwnerHistory.
Module CsrPathIqLoadPropagate.
Lemma propagated start env snapshots k q n a :
 DutTrace.legal start env snapshots k -> 0<=q<64 ->
 ExLoadAgHistory.paired snapshots k q n a ->
 destination (fst (snapshots k)) q = captured (fst (snapshots a)) q mod 128.
Proof.
 induction k as [|k IH];intros L B [D [N [A [G E]]]];[lia|].
 apply LdOwnerHistory.most_recent in D as [U [P W]].
 unfold destination. rewrite (CsrPathIqLoadTag.on_trace _ _ _ _ q L B),W by lia.
 destruct (Nat.eq_dec a k) as [->|R];[now rewrite G|].
 rewrite E by lia. unfold destination. rewrite Zmod_mod.
 apply (IH (DutEdge.previous _ _ _ _ L) B). split.
 - apply LdOwnerHistory.most_recent. split;[lia|]. split;[exact P|intros;apply W;lia].
 - split;[exact N|]. split;[lia|]. split;[exact G|intros;apply E;lia].
Qed.
End CsrPathIqLoadPropagate.
