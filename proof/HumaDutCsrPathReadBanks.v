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
Module CsrPathReadBanks.
Import LoadLogic Bus CsrPathHeld.
Definition aligned old st f :=
 match f with
 | Trap CsrPathTrapHeld.MEPC | Trap CsrPathTrapHeld.SEPC =>
   CsrPathReadValue.visible st (BankPins.addr (bank f)) (word old (physical f))
 | _ => True
 end.
Lemma alignment old st f : aligned old st f ->
 CsrPathReadValue.visible st (BankPins.addr (bank f)) (word old (physical f)).
Proof.
 destruct f as [| | | | | |[]];intro A;try exact A;
 unfold CsrPathReadValue.visible;apply Z.mod_1_r.
Qed.

Inductive family:=Shared (c:CsrPathHeld.key) | Machine (c:CsrPathMachineHeld.key).
Definition physical f := match f with
 | Shared c=> CsrPathHeld.physical c
 | Machine c=> CsrPathMachineHeld.physical c end.
Definition address f := match f with
 | Shared c=> BankPins.addr (bank c)
 | Machine c=> CsrPathMachineHeld.address c end.
Definition compatible (s:nat->IFF) k f :=
 match f with
 | Shared c=> aligned (fst(s k)) (fst(s(S k))) c
 | Machine c=> CsrPathMachineMask.compatible s k c end.
Lemma step init env s j f :
 DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 flag (fst(s j)) 89879=false ->
 word (fst(s(S j))) (physical f)=word (fst(s j)) (physical f).
Proof.
 destruct f as [c|c];[exact (CsrPathHeld.step _ _ _ _ c)|exact (CsrPathMachineHeld.step _ _ _ _ c)].
Qed.
Lemma physical_value d st f : observed d st -> word st 53425=address f ->
 word st 57202=word st (physical f).
Proof.
 destruct f as [c|c];[exact (CsrPathReadValue.physical_value _ _ c)|exact (CsrPathMachineValue.physical_value _ _ c)].
Qed.
Lemma sample init env s k f :
 DutTrace.legal init env s (S k) -> k<>O -> let old:=fst(s k) in let st:=fst(s(S k)) in
 CsrNormalReadResult.rv32 st -> word st 216475=address f -> compatible s k f ->
 bitSlice (word st 74574) 0 32=word old (physical f).
Proof.
 intros L NZ old st Width B Align.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as (e&J&T).
 destruct f as [c|c].
 - pose proof (CsrPathReadValue.captured _ _ _ c J T) as Sample. fold st old in Sample.
   change (bitSlice (word st 74574) 0 32=word old (CsrPathHeld.physical c)).
   rewrite <-Sample. apply (CsrPathReadValue.common _ _ c H Width B).
   rewrite Sample. exact (alignment _ _ _ Align).
 - pose proof (CsrPathMachineValue.captured _ _ _ c J T) as Sample. fold st old in Sample.
   rewrite (CsrPathMachineValue.common _ _ c H Width B),Sample.
   exact (CsrPathMachineMask.clean _ _ _ _ c (DutEdge.previous _ _ _ _ L) NZ Align).
Qed.
End CsrPathReadBanks.
