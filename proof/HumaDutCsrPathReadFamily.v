From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus HumaDutSlots HumaDutEdge HumaDutEdgeRetire.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutCsrPathGroupDone HumaDutCsrPathHeld HumaDutCsrPathReadValue HumaDutCsrPathResult HumaDutBankRef HumaDutBankPins HumaDutCsrPathPacket HumaDutCsrNormalReadResult HumaDutCsrPathRoute HumaDutCsrNormalOrigin HumaDutCsrNormalRequest HumaDutStatusBits HumaDutExMulResult HumaDutGprPacket HumaDutCsrNormalData HumaDutResultPath.
From Huma Require Import HumaDutCsrPathMachineHeld HumaDutCsrPathMachineTail HumaDutCsrPathMachineValue HumaDutCsrPathMachineMask HumaDutCsrPathTrapHeld HumaDutMatchDecodeBus.
From Huma Require Import HumaDutLoadCore.
From Huma Require Import HumaDutCsrPathReadBanks HumaDutCsrPathAliasWindow HumaDutCsrPathAliasRead HumaDutCsrPathAliasSample HumaDutWbRobGeneration HumaDutWbRobTransition.
From Huma Require Import HumaDutCsrPathSStatus HumaDutCsrPathHart.
Module CsrPathReadFamily.
Import LoadLogic Bus CsrPathReadBanks CsrPathAliasWindow.
Inductive row:=Stable (c:CsrPathReadBanks.family) | Changing (c:CsrPathAliasRead.key) | SStatus | Hart.
Definition value_at st f:=match f with Stable c=>word st (physical c) | Changing c=>CsrPathAliasRead.value_at st c | SStatus=>Z.land (word st 235490) 0x800de133 | Hart=>word st 235482 end.
Definition address f:=match f with Stable c=>CsrPathReadBanks.address c | Changing c=>CsrPathAliasRead.address c | SStatus=>256 | Hart=>3860 end.
Definition compatible s k f:=match f with Stable c=>CsrPathReadBanks.compatible s k c | Changing _|Hart=>True | SStatus=>CsrPathSStatus.compatible s k end.
Definition stable env s j k f:=match f with
 | Changing CsrPathAliasRead.MIP=>machine_ok env s j k
 | Changing CsrPathAliasRead.SIP=>sip_ok env s j k
 | _=>True end.
Definition protected env s k n f:=
 forall t m, WbRobGeneration.origin env s k n t m -> forall j, (S(S t)<=j<k)%nat ->
 WbRobTransition.clears s j n -> stable env s j k f.
Lemma physical_value d st f : observed d st -> word st 53425=address f ->
 word st 57202=value_at st f.
Proof.
 destruct f as [c|c| | ];[exact (CsrPathReadBanks.physical_value _ _ c)|exact (CsrPathAliasRead.physical _ _ c)|exact (CsrPathSStatus.physical _ _)|exact (CsrPathHart.physical _ _)].
Qed.
Lemma sample init env s k f :
 DutTrace.legal init env s (S k) -> k<>O -> let old:=fst(s k) in let st:=fst(s(S k)) in
 CsrNormalReadResult.rv32 st -> word st 216475=address f -> compatible s k f ->
 bitSlice (word st 74574) 0 32=value_at old f.
Proof.
 destruct f as [c|c| | ];[exact (CsrPathReadBanks.sample _ _ _ _ c)| |exact (CsrPathSStatus.sample _ _ _ _)| ].
 - intros L NZ old st W X _. exact (CsrPathAliasSample.sample _ _ _ _ c L NZ W X).
 - intros L NZ old st W X _. exact (CsrPathHart.sample _ _ _ _ L W X).
Qed.
Lemma carry init env s j k n :
 (forall q,DutTrace.legal init env s (S q) -> MatchDecodeBus.powered (env q)=true -> flag (fst(s q)) 89879=false -> word (fst(s(S q))) n=word (fst(s q)) n) ->
 DutTrace.legal init env s k -> (j<=k)%nat ->
 (forall q,(j<=q<k)%nat -> MatchDecodeBus.powered (env q)=true /\ flag (fst(s q)) 89879=false) ->
 word (fst(s j)) n=word (fst(s k)) n.
Proof.
 intro Step. induction k as [|k IH];intros P B D.
 - replace j with O by lia. reflexivity.
 - destruct (Nat.eq_dec j (S k)) as [->|T];[reflexivity|].
   destruct (D k ltac:(lia)) as [X Y]. rewrite (Step k P X Y).
   apply IH;[exact (DutEdge.previous _ _ _ _ P)|lia|intros q A;apply D;lia].
Qed.
Definition span init env s j k c:=carry init env s j k (physical c) (fun q=>CsrPathReadBanks.step init env s q c).
Lemma hold init env s j k f :
 DutTrace.legal init env s k -> (0<j<=k)%nat -> run env s j k ->
 stable env s j k f -> value_at (fst(s j)) f=value_at (fst(s k)) f.
Proof.
 intros P J D A.
 pose proof (span _ _ _ _ _ (Shared CsrPathHeld.MIDeleg) P (proj2 J) D) as T.
 change (word (fst(s j)) 235491=word (fst(s k)) 235491) in T.
 destruct f as [c|[]| | ];cbn [value_at CsrPathAliasRead.value_at].
 - exact (span _ _ _ _ _ c P (proj2 J) D).
 - rewrite T. pose proof (span _ _ _ _ _ (Machine CsrPathMachineHeld.MIE) P (proj2 J) D) as Y.
   change (word (fst(s j)) 235486=word (fst(s k)) 235486) in Y. now rewrite Y.
 - rewrite T. symmetry. exact (sip _ _ _ _ _ P (proj2 J) D A).
 - symmetry. exact (mip _ _ _ _ _ P J D A).
 - pose proof (span _ _ _ _ _ (Machine CsrPathMachineHeld.MStatus) P (proj2 J) D) as Y.
   change (word (fst(s j)) 235490=word (fst(s k)) 235490) in Y. now rewrite Y.
 - exact (carry _ _ _ _ _ 235482 (CsrPathHart.step init env s) P (proj2 J) D).
Qed.
End CsrPathReadFamily.
