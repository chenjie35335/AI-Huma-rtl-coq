From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
From Huma Require Import HumaDutReadRoute HumaDutLdStep HumaDutNoWrite HumaDutRdLookup
 HumaDutGprPositiveLookup HumaDutLdClass HumaDutNpcFetch.
From Huma Require Import HumaDutFaultGate HumaDutFaultLegal.
From Huma Require Import HumaDutStqWrite HumaDutPipelineBranch HumaDutNpcDeepVector HumaDutLoadHistory
 HumaDutNpcDeepRaw HumaDutNpcDeepRob HumaDutSeqDecode.
Module PipelineBruBusyLegal.
Import FaultLegal.
Lemma code d st : observed d st -> PipelineBranch.supported (word st 209152) ->
 PhysicalGuard.read d st 216342 false.
Proof.
 intros H [Op Valid]. pose proof (chain _ _ H route wired) as T.
 assert (Hit:existsb (flag st) (keys route)=true).
 { apply existsb_exists.
   assert (Member:forall k,existsb (Z.eqb k) (keys route)=true -> In k (keys route)).
   { intros k W. apply existsb_exists in W as [x [I E]]. apply Z.eqb_eq in E. now subst x. }
   assert (X:LoadHistory.opcode (word st 209152)=word st 209152 mod 128).
   { exact (StqWrite.cut_zero _ 7 ltac:(lia)). }
   unfold NpcDeepRob.valid in Valid.
   destruct Op as [Br|[Jr|Ja]].
   - rewrite Br in Valid. destruct (proj1 Valid eq_refl) as [A B].
     assert (R:0<=LoadHistory.funct3 (word st 209152)<8) by exact (bitSlice_bounds 12 15 _).
     assert (D:forall k p n c,row_at cells p n=Some (eqn k (test (RV.lit 32 c) code_expr)) ->
       0<=c<2^32 -> c=Z.lor (Z.shiftl (LoadHistory.funct3 (word st 209152)) 12) 99 ->
       flag st k=true).
     { intros k p n c P C V. rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H _ _ _ _ P C)).
       unfold hit. rewrite LoadHistory.canonical. unfold LoadHistory.key. rewrite X,Br,V,Z.eqb_refl. reflexivity. }
     destruct (Z.eq_dec (LoadHistory.funct3 (word st 209152)) 0) as [F|F].
     + exists 209777. split;[apply Member;vm_compute;reflexivity|]. apply (D _ 198%nat 157%nat 99);[vm_compute;reflexivity|lia|rewrite F;reflexivity].
     + destruct (Z.eq_dec (LoadHistory.funct3 (word st 209152)) 1) as [G|G].
       * exists 209772. split;[apply Member;vm_compute;reflexivity|]. apply (D _ 198%nat 156%nat 4195);[vm_compute;reflexivity|lia|rewrite G;reflexivity].
       * destruct (Z.eq_dec (LoadHistory.funct3 (word st 209152)) 4) as [I|I].
         -- exists 209769. split;[apply Member;vm_compute;reflexivity|]. apply (D _ 198%nat 155%nat 16483);[vm_compute;reflexivity|lia|rewrite I;reflexivity].
         -- destruct (Z.eq_dec (LoadHistory.funct3 (word st 209152)) 5) as [J|J].
            ++ exists 209754. split;[apply Member;vm_compute;reflexivity|]. apply (D _ 198%nat 154%nat 20579);[vm_compute;reflexivity|lia|rewrite J;reflexivity].
            ++ destruct (Z.eq_dec (LoadHistory.funct3 (word st 209152)) 6) as [L|L].
               ** exists 209749. split;[apply Member;vm_compute;reflexivity|]. apply (D _ 198%nat 153%nat 24675);[vm_compute;reflexivity|lia|rewrite L;reflexivity].
               ** assert (U:LoadHistory.funct3 (word st 209152)=7) by lia.
                  exists 209744. split;[apply Member;vm_compute;reflexivity|]. apply (D _ 198%nat 152%nat 28771);[vm_compute;reflexivity|lia|rewrite U;reflexivity].
   - rewrite Jr in Valid. exists 209793. split;[apply Member;vm_compute;reflexivity|].
     rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209793 198 158 103 ltac:(vm_compute;reflexivity) ltac:(lia))).
     unfold hit. rewrite LoadHistory.canonical. unfold LoadHistory.key. rewrite X,Jr,(proj2 Valid eq_refl). reflexivity.
   - exists 211242. split;[apply Member;vm_compute;reflexivity|].
     rewrite (ReadRoute.bit_value _ _ _ _ (SeqDecode.jal d st H)),X,Ja. reflexivity. }
 rewrite Hit in T. exact T.
Qed.
End PipelineBruBusyLegal.
