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
From Huma Require Import HumaDutFaultGate.
From Huma Require Import HumaDutCsrPathField HumaDutLoadHistory HumaDutFenceNextDenied HumaDutFenceNextDecode HumaDutFenceNextFetch.
From Huma Require Import HumaDutFaultLegal HumaDutFenceFaultArithmetic HumaDutFenceFaultSystem
 HumaDutFenceFaultMemory HumaDutFenceFaultBranch HumaDutFenceFaultEcall HumaDutPipelineFenceDecode
 HumaDutFaultVector HumaDutFaultFetch HumaDutLoadDecode HumaDutLoadFetch HumaDutSequential
 HumaDutCsrIrq HumaDutFence HumaDutModeNextLegal.
Module PipelineTrapFence.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma fetch:LoadDecode.accepted st=true -> NpcFetch.fetched st=true.
Proof.
 intro Acc. apply andb_true_iff in Acc as [_ OK].
 pose proof (tap_bit d st H 208733 42 277 ltac:(vm_compute;auto)) as VM.
 pose proof (tap_bit d st H 209065 160 318 ltac:(vm_compute;auto)) as Good.
 assert (First:PhysicalGuard.read d st 209080 (NpcFetch.fetched st)).
 { apply (compute _ _ H 209080 1 161 437
     (VExprCond (node 208733) (node 209065) (RV.lit 1 1)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in VM,Good.
   rewrite VM,Good. unfold NpcFetch.fetched,NpcFetch.vm,NpcFetch.valid_page.
   destruct (flag st 208733),(flag st 209065);reflexivity. }
 pose proof (gate_and d st H 209124 167 90 209080 209087 _ _ ltac:(vm_compute;reflexivity)
    First (tap_bit d st H 209087 162 367 ltac:(vm_compute;auto))) as Both.
 pose proof (gate_drop d st H 209125 191 81 224626 209124 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit d st H 224626 190 105 ltac:(vm_compute;auto)) Both) as Fetch.
 rewrite (ReadRoute.bit_value _ _ _ _ Fetch),!andb_true_iff in OK. tauto.
Qed.
Hypothesis K:FenceFetch.sf_key (word st 209152)=0x12000073.
Hypothesis Perm:flag st 74394=true.
Lemma full_miss k p n c :
 row_at cells p n = Some (eqn k (test (RV.lit 32 c) (node 209152))) ->
 0<=c<2^32 -> FenceFetch.sf_key c<>0x12000073 -> PhysicalGuard.read d st k false.
Proof.
 intros L W F. apply (compute _ _ H _ _ _ _ _ _ L).
 destruct (PhysicalPc.get d st H 209152 32 197 62 ltac:(vm_compute;auto)) as [C D].
 unfold test,ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in D. rewrite D.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((c mod 2^32) =? (word st 209152 mod 2^32))))) = value 1 0).
 rewrite (Z.mod_small c _ W),(Z.mod_small _ _ C).
 destruct (Z.eqb_spec c (word st 209152)) as [E|E];[subst c;exfalso;exact (F K)|reflexivity].
Qed.
Lemma system:word st 214139=0 /\ word st 214080=0 /\ word st 214000=0 /\ word st 224209=0 /\ word st 224069=0.
Proof.
 pose proof (full_miss 209569 198 131 115 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;discriminate)) as R209569.
 pose proof (FaultGate.left _ _ H 214103 217 150 209569 214023 ltac:(vm_compute;reflexivity) 11 70 ltac:(vm_compute;auto) R209569) as R214103.
 pose proof (FaultGate.right _ _ H 214113 221 670 209125 214103 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R214103) as R214113.
 pose proof (FaultGate.right _ _ H 214123 246 104 104581 214113 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R214113) as R214123.
 pose proof (FaultGate.drop _ _ H 214139 247 369 208728 214123 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R214123) as R214139.
 pose proof (FaultGate.left _ _ H 214044 217 149 209569 214034 ltac:(vm_compute;reflexivity) 42 286 ltac:(vm_compute;auto) R209569) as R214044.
 pose proof (FaultGate.right _ _ H 214059 221 669 209125 214044 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R214044) as R214059.
 pose proof (FaultGate.right _ _ H 214069 246 103 104581 214059 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R214059) as R214069.
 pose proof (FaultGate.drop _ _ H 214080 247 368 208728 214069 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R214069) as R214080.
 pose proof (FaultGate.left _ _ H 213964 217 148 209569 213953 ltac:(vm_compute;reflexivity) 94 949 ltac:(vm_compute;auto) R209569) as R213964.
 pose proof (FaultGate.right _ _ H 213979 221 668 209125 213964 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R213964) as R213979.
 pose proof (FaultGate.right _ _ H 213989 246 102 104581 213979 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R213979) as R213989.
 pose proof (FaultGate.drop _ _ H 214000 247 367 208728 213989 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R213989) as R214000.
 pose proof (full_miss 209564 198 130 1048691 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;discriminate)) as R209564.
 pose proof (FaultGate.right _ _ H 224181 217 147 209125 209564 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R209564) as R224181.
 pose proof (FaultGate.right _ _ H 224197 221 667 104581 224181 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R224181) as R224197.
 pose proof (FaultGate.drop _ _ H 224209 246 101 208728 224197 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R224197) as R224209.
 pose proof (full_miss 209462 198 118 273678451 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;discriminate)) as R209462.
 pose proof (full_miss 209471 198 119 2065694835 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;discriminate)) as R209471.
 pose proof (full_miss 209472 198 120 807403635 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;discriminate)) as R209472.
 pose proof (full_miss 209487 198 121 270532723 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;discriminate)) as R209487.
 pose proof (FaultGate.left _ _ H 223514 217 146 209487 73420 ltac:(vm_compute;reflexivity) 94 948 ltac:(vm_compute;auto) R209487) as R223514.
 pose proof (FaultGate.skip _ _ H 223544 246 100 209472 223532 223514 ltac:(vm_compute;reflexivity) 221 666 ltac:(vm_compute;auto) R209472 R223514) as R223544.
 pose proof (gate_or _ _ H 223583 247 366 209471 223544 false false ltac:(vm_compute;reflexivity) R209471 R223544) as R223583.
 pose proof (FaultGate.skip _ _ H 223587 251 344 209462 223569 223583 ltac:(vm_compute;reflexivity) 250 397 ltac:(vm_compute;auto) R209462 R223583) as R223587.
 pose proof (tap_bit d st H 223448 94 947 ltac:(vm_compute;auto)) as P.
 pose proof (ModeNextLegal.ite d st H 74394 104 716 223448 (RV.lit 1 0) (RV.lit 1 1)
   _ false true ltac:(vm_compute;reflexivity) P eq_refl eq_refl) as G.
 assert (Z:flag st 223448=false).
 { pose proof Perm as D. rewrite (ReadRoute.bit_value _ _ _ _ G) in D.
   destruct (flag st 223448);[discriminate D|reflexivity]. }
 rewrite Z in P.
 pose proof (gate_or d st H 223601 266 179 223448 223587 false false
    ltac:(vm_compute;reflexivity) P R223587) as U1.
 pose proof (FenceDecode.sf_equal d st H) as U2.
 unfold FenceDecode.sf_hit in U2. rewrite FenceFetch.canonical,K in U2.
 pose proof (ReadRoute.logic_mux d st H 223614 267 721 209449 223601 223587 true false false
    ltac:(vm_compute;reflexivity) U2 U1 R223587) as R223614.
 assert (R216342:PhysicalGuard.read d st 216342 false).
 { pose proof (FaultLegal.chain d st H FaultLegal.route FaultLegal.wired) as T.
   assert (Hit:existsb (flag st) (FaultLegal.keys FaultLegal.route)=true).
   { apply existsb_exists. exists 209449. split.
     - assert (Member:forall k,existsb (Z.eqb k) (FaultLegal.keys FaultLegal.route)=true ->
           In k (FaultLegal.keys FaultLegal.route)).
       { intros k W. apply existsb_exists in W as [x [I E]]. apply Z.eqb_eq in E. now subst x. }
       apply Member;vm_compute;reflexivity.
     - exact (ReadRoute.bit_value _ _ _ _ U2). }
   rewrite Hit in T. exact T. }
 pose proof (FaultGate.right _ _ H 216352 431 490 209125 216342 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R216342) as R216352.
 pose proof (FaultGate.right _ _ H 216363 433 654 104581 216352 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R216352) as R216363.
 pose proof (FaultGate.drop _ _ H 216371 436 942 208728 216363 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R216363) as R216371.
 assert (R209402:PhysicalGuard.read d st 209402 false).
 { pose proof (decode_eq d st H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as R.
   unfold hit in R. rewrite LoadHistory.canonical,(FenceDenied.lower _ K) in R. exact R. }
 assert (R209404:PhysicalGuard.read d st 209404 false).
 { pose proof (decode_eq d st H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as R.
   unfold hit in R. rewrite LoadHistory.canonical,(FenceDenied.lower _ K) in R. exact R. }
 assert (R209413:PhysicalGuard.read d st 209413 false).
 { pose proof (decode_eq d st H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as R.
   unfold hit in R. rewrite LoadHistory.canonical,(FenceDenied.lower _ K) in R. exact R. }
 assert (R209426:PhysicalGuard.read d st 209426 false).
 { pose proof (decode_eq d st H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as R.
   unfold hit in R. rewrite LoadHistory.canonical,(FenceDenied.lower _ K) in R. exact R. }
 assert (R209427:PhysicalGuard.read d st 209427 false).
 { pose proof (decode_eq d st H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as R.
   unfold hit in R. rewrite LoadHistory.canonical,(FenceDenied.lower _ K) in R. exact R. }
 assert (R209438:PhysicalGuard.read d st 209438 false).
 { pose proof (decode_eq d st H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as R.
   unfold hit in R. rewrite LoadHistory.canonical,(FenceDenied.lower _ K) in R. exact R. }
 pose proof (FaultGate.skip _ _ H 223662 820 198 209438 223648 223614 ltac:(vm_compute;reflexivity) 820 47 ltac:(vm_compute;auto) R209438 R223614) as R223662.
 pose proof (FaultGate.skip _ _ H 223725 821 148 209427 223711 223662 ltac:(vm_compute;reflexivity) 821 63 ltac:(vm_compute;auto) R209427 R223662) as R223725.
 pose proof (FaultGate.skip _ _ H 223805 821 608 209426 223787 223725 ltac:(vm_compute;reflexivity) 821 498 ltac:(vm_compute;auto) R209426 R223725) as R223805.
 pose proof (FaultGate.skip _ _ H 223863 822 37 209413 223850 223805 ltac:(vm_compute;reflexivity) 821 939 ltac:(vm_compute;auto) R209413 R223805) as R223863.
 pose proof (FaultGate.skip _ _ H 223932 823 198 209404 223919 223863 ltac:(vm_compute;reflexivity) 823 22 ltac:(vm_compute;auto) R209404 R223863) as R223932.
 pose proof (FaultGate.skip _ _ H 224016 824 15 209402 224000 223932 ltac:(vm_compute;reflexivity) 823 902 ltac:(vm_compute;auto) R209402 R223932) as R224016.
 pose proof (FaultGate.right _ _ H 224027 824 160 209125 224016 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R224016) as R224027.
 pose proof (gate_or _ _ H 224041 824 305 216371 224027 false false ltac:(vm_compute;reflexivity) R216371 R224027) as R224041.
 pose proof (FaultGate.right _ _ H 224056 824 450 104581 224041 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R224041) as R224056.
 pose proof (FaultGate.drop _ _ H 224069 824 595 208728 224056 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R224056) as R224069.
 repeat split.
 - exact (FaultGate.zero _ _ _ R214139).
 - exact (FaultGate.zero _ _ _ R214080).
 - exact (FaultGate.zero _ _ _ R214000).
 - exact (FaultGate.zero _ _ _ R224209).
 - exact (FaultGate.zero _ _ _ R224069).
Qed.
End Circuit.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s(S j)).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis S0:CsrIrq.synchronous old=true.
Hypothesis Arb:CsrIrq.arbitration old st.
Let Active:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Lemma impossible : LoadDecode.accepted st=true ->
 (LoadHistory.key (word st 209152)=15 \/ LoadHistory.key (word st 209152)=4111 \/
  (FenceFetch.sf_key (word st 209152)=0x12000073 /\ flag st 74394=true)) -> False.
Proof.
 intros Acc K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (IRQ:word st 208728=0).
 { apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H Active),<-(proj1 Arb). exact I. }
 destruct (FaultFetch.clear d st H Active IRQ (fetch d st H Acc)) as (_&P&Q).
 assert (A:word st 209152 mod 128=15 \/ word st 209152 mod 128=115).
 { rewrite <-PipelineFenceDecode.low.
   destruct K as [B|[B|[B _]]];[rewrite B;left;reflexivity|rewrite B;left;reflexivity|].
   right. rewrite (FenceDenied.lower _ B). reflexivity. }
 destruct (FenceFaultMemory.clear d st H ltac:(lia)) as (M & N & X & Y).
 pose proof (FenceFaultBranch.clear d st H ltac:(lia)) as D.
 assert (Z:word st 99521=0).
 { destruct K as [K|[K|[K G]]].
   3: { destruct (system d st H K G) as (U&R&T&J&V).
        exact (FaultVector.clear d st H M N P U R T X Y J V Q D). }
   all: assert (B:word st 209152 mod 128<>115) by (rewrite <-PipelineFenceDecode.low,K;discriminate);
     destruct (FenceFaultEcall.clear d st H B) as (U&R&T&J);
     exact (FaultVector.clear d st H M N P U R T X Y J (FenceFaultSystem.clear d st H B ltac:(auto)) Q D). }
 pose proof (proj2 Arb I) as C. rewrite S0 in C. unfold flag in C. rewrite Z in C. discriminate C.
Qed.
Theorem contract : FenceTrace.contract st i.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. split;[|split].
 - intro D. destruct (FenceDecode.order d st H D) as [A [_ U]].
   unfold hit in U. rewrite LoadHistory.canonical,Z.eqb_eq in U. exfalso.
   exact (impossible A (or_introl (eq_sym U))).
 - intro D. destruct (FenceDecode.fencei d st H D) as [A [_ U]].
   unfold hit in U. rewrite LoadHistory.canonical,Z.eqb_eq in U. exfalso.
   exact (impossible A (or_intror (or_introl (eq_sym U)))).
 - intro D. destruct (FenceDecode.sfence d st H D) as [A [_ [U G]]].
   unfold FenceDecode.sf_hit in U. rewrite FenceFetch.canonical,Z.eqb_eq in U. exfalso.
   exact (impossible A (or_intror (or_intror (conj (eq_sym U) G)))).
Qed.
Theorem checker n : (12<=n<=16)%nat -> PhysicalEvent.passes st n.
Proof. exact (FenceTrace.check _ _ _ _ L contract n). Qed.
End Trace.
End PipelineTrapFence.
