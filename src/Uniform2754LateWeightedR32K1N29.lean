import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K1N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,29,32⟩
def factors := Factors.ofNum 5213 9606 5879

private def p32 : Recipe := ⟨0,65537,0xd1791d43f17375400d12db103278f91000d3791d43f17375400d32db103278f91000d5791d43f17375400d52db103278f91000d7791d43f17375400d72db103278f91000d9791d43f17375400d92db103278f91000db791d43f17375400d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨497,65538,0xd7b218044399f6d00d7b36da35cf600000d7b44e015eea9c700d7e6947a5b6684d00d7f13ec8f1618c300d7f7527a026720700d72456eab225f1600d77a5fc4a2d7f1700d7a911c7f248b0000db1d51e59c6f97200d7134b63acad1e900db6ecbab7d1cd6d00d7609758254177800dbcc9cf025e50a100d7b4e6dd802cc1500dd152e196b44ee500d7fb2da9a9b550500dd2b716dd5d07c300d7c5a5bc878585300db9ecd396ec9b1900cf9c16227365cdc00d7b324d19a06e1300d7b47a70b362ea700d7b55aceb55786e00d7e7e28fd945bf800d7f28cde6f40c6d00d7f8a08f80465b200d725d5d494b15d000d77bdeae85635d000d7aa90b1d4d41b800d96d9d064409b7600d713e6d60ec292900d9d66720803357c00d761666c21f953900db27a689e2fa1ee00d7b5f3aad699abd00db641caa7ec386f00d7fc7bbf27948b000db7e908a8aee73400d7c724a66a10f0c00d9e9f28b0a6496900cfb2e76f2f5c83e⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨648,65538,0xd7a3734c991a65700d7a6165652764c00000000000000000000d740c5451cb350600d74c4d32cc924490000000000000000000d320beb0954c2ee00d3cba4978abbaa300dbecd28cfc5cf9500d7be0a91e1b443700dbf9e7f19c096dc00d7c52b3f42b6b9800dbeb4d20ef96aa700d7a7e3aa9720c9b00dbafa5827b3ab4b00d753b766dff38b900db212f2a35b2f3400d523d3db73d7b7f00d3c6b422c13c5fb00cb751511bf0e8f30000000000000000000d7a5bbebae7e05500d7a860833b43ebc0000000000000000000d742c0917cebf2000d74e4f3154739b90000000000000000000d324aa503ae0b2f00d3d00628d3cd15200db401213e1ed0f500d7c031ff3009c9c00db494263327ffd000d7c77677a89c2bd00db407a6db6b9f2300d7aa2ee6892acdf00db1a7abe7d11ce100d755bda525970fd00d97a526aede503900d52628bb796ac2800d31abaa65abed2100cb367d371953426⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨337,72065,0xd5d2220746e578a000000000000000000000000000000000000d50f83d6af235fd000000000000000000000000000000000000cf8b8c63fa6d01a00dba06dd2ebe47ba00d767645f27834a100db6eb9150885bbd00d7367a357a225a900db27f86e3de2bbd00d5d5f5fa7d038cc00d99d9733200c5d800d51bd04b28a07e200d795e4b000b4ca000d141665c264c09800cfb50ea3d383c7c00c5fe2012856bf6c000000000000000000000000000000000000d5d5bcd706a368a000000000000000000000000000000000000d5114f6505f73bd000000000000000000000000000000000000cf8602a8ca6632800db11052dbfafaa400d76a21ba617e87600d9e2a10c2da34ba00d738e25bb968b5200d986d9a0e6ebaf400d5d995b436e83e500d9127d3bbbe38b600d51dab2840a29c700d70e366fdc224da00d13f42a086f1cd300cf166768146b5c500c5d94a603468b9a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨479,79569,0xd92c5bf10a57c2e00d57da6c3ed610ea00d7dde3629b1343d00d52629d556976ee00d754644898aa80100d37e44be7fd060900d59914f5965544b00d178db208e155e300d342e3e2d277d2500cd1157485da8b0100c9c27e65238083000c1713937d1d8231⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨560,85513,0xcfdef01e5cf81c800cfec770649d479000cff5595cb5dabe500cd49617bec0a85c00cd7eabaaa5d8cae00cd9d08cbcbb9bca38c50c84d551a454d00c7b711468f155b500c93025fb68d1e4100d77f3bd2eebce8f00d3360e31f56c04300d718603c47eabd700d1b716933ff41c700d567993e3510d6700cffb66da65bb8ac00d37812808329bb100cdb04d5866a302400cfdfeb05e03eaf400c963eee7b03810800c7124583c7abc5c00bd988905f3810f800cfdfc4aedfb615800cfed4b96cc9272000cff62ded3898b7500cd4a39d8ad8bd5000cd7f8407675a1a400cd9de1288d3b0bd38c512857b6211f2e00c7b8f7b7905c40300c9311933e97556800d5fc816be442b4e00d3367e0a8cd309100d57629f197e149100d1b7bb32e12127900d3e2476a494a59600cffc3b6ae87983c00d1fd3215ffa8d5600cdb125b5282451700cf4bb8c536da32e00c964e22030db82f00c5739c9a1a5961e00bd9b237fbf92e85⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨652,89846,0xcd2559c67ffae2c00cd2d77f507b98ec0000000000000000000c98f06abed3562c00c9ccfb205a0fde80000000000000000000c184a50e7afea3400c505100a6f35cda00d509c469bf762ff00cfa5a3c96eda15b00d371aeb0b94e59900cf1b127a087b82800d1c0949ca150bdb00cd331cce44d013200cfc174943180a6500c9f63f91a14a36d00cd262ee2cc2343a00c58dea5aa3afd2500c33a201c637607900b9c50a7780ee1c20000000000000000000cd265e32f714cd400cd2e7ed6af2ece60000000000000000000c990c5c03f7fddf00c9cecb8d3763ddb0000000000000000000c18b1c25a62304200c5069fb08bc1bb300d361df69618384600cfa6e646d56f33100d1ef38b88e1be3300cf1bf397101508700d12dcb97724479300cd34255c95c9e7300cf30be6202a135600c9f81b004dd4f9200cb93febf969254700c58fa7da2af7b7900c1ae639294dcaae00b9c5a8084716c6e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨693,92283,0xc95fe1f223eb66a000000000000000000000000000000000000c5f13bab7d8514d000000000000000000000000000000000000bf313de4e83f15600d14dae938520d2b00cd05d0ab24dd0d400cfc409fd52ffc1700cb561cb1ce665e400cf0aae327de6dc600c967baa5263c5be00cd043279774760400c71901b37377ca300c94920b14ef333100c163dce38c0a00d00bf55dbfec4c21a000b593ab9b9e8964d000000000000000000000000000000000000c961aff71e3b572000000000000000000000000000000000000c5f42d7ef3f7bf4000000000000000000000000000000000000bf35933d231a07000cfbd254ca63450b00cd0707f0b36e92900cf2f5cb913dbd8c00cb57bfef66c8db300cd676d90ed8cf1100c9698dbe6babdf300cb613d46ef5725e00c71a8c3681da95e00c7c4067a5d8d57400c16645a022a78fb00bdd6e5d0b33ee0200b594d0a3f6d68e0⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨754,93896,0xcd08be5f8bcb45500c936c5c82dd0c6000cb6208273b10b0e00c78d7613f67cde000c998156d5b88a1100c592d442823b50a00c77ebb8878e60a400c31edc454cbda3900c3b70e54afb7ab300bbd462f5ad6f5c300b9b11da349c934700b104eda8581f76e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨554,95863,0xc18232919e829dc00c19073bad7a2bb500c199d064fa1a65a00bd987b3ee385eea00bde99bef8d2ae9000bf0bead3755168538b5143a7330ccbb300b789f9fc65e010700b90d7c046667a4200c9c315d55ac43f500c55c607faf49eb300c92416ddadcfe0100c3b01b2ed55212e00c7416c20a60e50c00c1a03139d96b55300c5166d1fd8bbab100bf1a9573b71432f00c10970e6dd1d12200b939da4b627834700b5fea5849470e8a00ad58bc2bbba15cf00c187f64e1c5eafa00c1963777557ecd400c19f942177f677800bda1ec544e2ed3000bdf30d04f7d3cd500bf10a35e2aa5da738b53ef1da8f6b90c00b797771c2f618c000b9143a944b2862000cd12a1def14ed2c00c560741ff8f345200cb63a9b7bd7c76900c3b55bf374c443300c98761616132be500c1a5f4f6574767100c75306b01f2fc3b00bf1f4dfe6c68a5100c34336f19c8d3df00b94098db4738f2300b936e50d83cfedd00ad683683a8623b3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨779,97616,0xbd8d70d4214e57d00bd9bcf398bde6390000000000000000000b9afc9238f8691c00bb035378b138aa80000000000000000000b18ca6d03ac0d6200b3e1518843edb3000c5df1620f1f225800c16f2ebe6241d5c00c530ab3b479df5500bfbeeb76ed1074e00c3497c5488e43a100bda5d667c0ea4fc00c11dfe51f90963100bb205fb30f9462300bd2f80e9832cd9400b56796cc1f0be9200b3259173c607dae00a98ffb61033f9f00000000000000000000bd9a3e1090e326100bda8be96502ba890000000000000000000b9c4cdf1ee0de6600bb0e36c38ec10560000000000000000038b30a47d6f6f8b1800b504d705bcb45c700c923ae1cf6cd88d00c1786a1b288b6cd00c772fb00169c5e900bfcae244bcb434100c59132dc0f0fa6b00bdb2dd04862ddd600c35c3d84607566400bb2b807973dd3ac00bf718fc05631c4400b57d0a86ab1334400b56576b430c9e0800a9e05b2ecd05ed7⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨913,98332,0xb9a3bd1e3b5c5ab000000000000000000000000000000000000b5f84a5df593d5a000000000000000000000000000000000000af330f1db5fe80300c1ee443e1f7922f00bd79a2eac075cc000c13883fb802a2e000bbc96f916cf54d200bf516610a152e3c00b9afb550196a56f00bd27b9fc099edbe00b7264fad618cf9600b947399ce3c1d9300b14bdea08b809f600af409507578889500a5725083feca5f1000000000000000000000000000000000000b9b9ffed04ace4b000000000000000000000000000000000000b70f444666e6562000000000000000000000000000000000000af98b5666e4a1d900c52cec14427164400bd894a88f7b411e00c37c88f565775c400bbdde9f608af26100c19ad57f8fefa6500b9c6394f3a8b30c00bf68177edcd6e7400b73a3d3336e24e800bb8e722f017432400b175886ec18277800b1865b77089dc9000a5ddbacf9bde232⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1146,98542,0xc1341042748939c00b99a2fcb85427d400bf84ac15d0a741a00b7f2594ce975dc100bda1d2830c51e0000b5d82edbbb9335400bb68fa68b2ebff200b339a5f07f6cf5000b77b89e8bc394c800ad354697667102f00ad6691ab8f5a34000a18ed404cb8cfa6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨690,118572,0xb3a011769bdaf8400b3b14a6b9d5428800b3bc9a18e5be52500af717416a98d67500afb94b269dff17400afe23a2093cd8aa38a5da2b3ece78b1e00a947d6fae741c5b00a9c1afc785655a300bdfafe347c43c9e00b9271f2f553138c00bd098e99d40579800b726fb067fd717100b9d4f3877b58cb100b3c44ee70bd888f00b74a3b6a45e77ed00affc33b5bd926c700b312af41e1d644200ab0621041d727c700a7e6c457d435a66009dda6a2971e5002⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨302,116256,0xaf9fa7aaa9dbd8300afafd8c0174f1460000000000000000000ab8b58ca737344200abd8e38ae56bdbf0000000000000000000a33ec393ac4765100a5859ca8d2763c300b9d97eebdef447100b5118293427403000b7fa295d3ed727a00b3178583240e18900b5cbeae385f365500afbb2a9b45ad70d00b35496a4c6bdfb800ad065d0fe318f0c00af3f91dc542a8f600a72671e0a830cec00a503f470dcfa31e009b0420b381903f0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨331,114682,0xabb5a1a37398128000000000000000000000000000000000000a7ce88c35892d850000000000000000000000000000000000009fdadc4347a7c0a00b5cd6f3351eacd700b10a3337fffdc0c00b3f4f85af70692200af14f80a2f137a700b1d175f66c57e2d00abc29caf2db8ff500af627aaa5a76c9600a90d28b3fbc45cf00ab58e74c6ff60cd00a3079e7e58c199400a115f742a06164c0095d0ca53c1a0e3f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨366,113926,0xb1d3bc7991b9e2600ad0c79ba460feb100affece8aba54d3100ab18f4e155dc41e00addc26f5061b1ba00a7c8bb3ccc9db9800ab65ccb2bf998ff00a50107b2aff517a00a745eaabb6d8955009d5e890ee4b27ee009bf868f590af612009137ac8d806ed0b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,114705,0xa39c3cb951db04d00a3ac662d25ba06b00a3b703896ad13bf009f68be91b3b8278009fb16f8aa3cb3c6009fdadaae1f4968238958a64ddb7df338009922b265925e6c000998f352378e89cc00ade10fd89143a8e00a910eda2ed0ab8e00ad03d91655ac7fc00a71991024760b0900a9d995c3d8a46ff00a3be3edb3303ed700a75325738a576c1009ff5230d3ced14f00a30de94861a0ee00099d19df5b14269200979deb8a9398942008d96322f2b81aab⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨271,115764,0x9f9d59f327fd38b009fad0cc72d9069f00000000000000000009b77f1a37a75682009bc55b02d7236ce0000000000000000000931cf44c80cfd5500955d82488bb9f9900a9e4ea4555d5ab500a50fe58732a504800a903d1a39c360e100a316701548eb25f00a5d7e84756447fb009fb80411f927e5200a35823d5c314493009bf92465c164cfb009f3300c38c2c4f90097075e7654a1f740093e3c88591d41d60089ce936f1a3686c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨298,116057,0x9bae5149804b4c600000000000000000000000000000000000097b2423feadbbec0000000000000000000000000000000000008fb027cc60da6b300a5e7df269bbf4ed00a10f7f08939687e00a5053a84871fa4c009f164bbda64d18800a1dcc2417c9c343009bbb10e34882e2a009f6103f71eefb2e0097fcf63b90bf512009b48d75ba4f5b030091dc866aeb24b2d00910643553efa6060085a513a92873c50⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨328,116211,0xa1f02f6217149b5009d12038df2e02b300a109465a31c866c009b18707d652a5ea009de294aedf8f0e80097bb8ffb456c9b2009b60105fa1c84840093e1312fcc4c69f0097368bc1ea667d6008d41de59f572cdf008be181b8509313900811f6ece3d39b09⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨281,117277,0x938cc1551692a7f00939c737d473fb390093a6c27ffce11cf008f5310060eb3278008f971b2cb218c58008fbde05e807135f388575c9d38f3f5d100890dd8d468bc2ea0089717bd2a7d4194009dfa2e698e48c9500991448f19d2c3ea009d0b4286dee26a4009716668dd65ca020099db33990311fb00093adc870b032b4100974b9227322aed5008fd67a8aad875240093024f38a7de73d0089ae7650a199349008792067f6fd0e6f007d816f544669cca⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨228,118256,0x8f8d0584b8b76f5008f9c2f2f02c51b800000000000000000008b62de788632c4d008bab71272f5c29e000000000000000000083119fc16e61696008547860354c2bbe0099f93389b8d9ad4009510ee13520393d009908f867c67a3be00931183fa58b97870095d6de39ff6424b008fa6c70798cc4dc0093503e2a60d0b19008bdbfce7e10581f008f26e1fc47492c30085eacf50594d1290083dbb93893cff630079bac4698d69148⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨257,118329,0x8b9dc813c76c3e8000000000000000000000000000000000000879bc2baa984bb50000000000000000000000000000000000007fa0d78c40d60930095f8c1ba251cc0500910f22961e943ad009509225e8e9bd3c008f10a5c3997bc760091dad05689e9387008baa0f5427f1cc9008f5975e9c0402260087e1eaed24dc219008b3d6946d0980de0081c162f6f7d12120081032d5755758f4007596e096386d8b7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118267,0x91ff79c6430d4b4008d111fbe903d77600910cc7b4e8ef045008b12cd4d30cb981008de0ef0e9cefdad0087abcce61341ffd008b59b943577e7870083cac0c54410cf700872e0240ff84942007d37291c5c344b9007bce3d13a3ccdf100711699ea1830586⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118901,0x838596705252bd300839414916996c8a00839dc08592787a3007f53a7259688ffa007f9238b024ac380007fb597bc30ebe930075a1fbff65c817d00791bc63880074da00797598871cce061008f027f60f98c8dc00891374934421a65008d0d5d137c6b0f2008711f5d85fde22e0089d9eb85ed79f4e0083a4282d06e51010087484b311e12852007fcbd26456bca890083023f00c7e02170079ae908fb5c27c00077829b37ccb1fde006d81e4d32f30542⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119222,0x7f80e65a22c993f007f8f395b056cbc000000000000000000007b5a82de55f43c7007b9f0d05850afef000000000000000000071a95421c087add0075380e69cbbe7780089f6e90c550126300850b36ead954bd80089057186783ab61008309851d961f6ae0085cdb994012d9ac007f9918b8f054daa008348497c839f5d3007bcc208c4b37e7c007f1fdc44b1814dc0075d3d5b6ea82c73007315a8fa3a7f35300633da312ce3ee91⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118901,0x7b82be62a480a390000000000000000000000000000000000007778e4ec1fc7a390000000000000000000000000000000000006db5e3f53153b6f0085e3198d31fa1c8008100a88c10412120083f82930fda354e007f005ef656eb1630081c0a8e29069832007b8e33e89dd2f7c007f4376831d376430077bb7dfeb12092c007b2174942f29a6300716fd14a37a6344006914813f477e9bb0059e5fb7230f0fb9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118777,0x81d255dc6991976007befb5cdfe8c43f007fe673a8414d1b50079ee61742a6c51d007dae3cc6331a85600777ab77b362a645007b2dba3f78cf381007380bc97d25a8210075e55ed2e63c34f0069fe0ac42f8c935005f03f342baa08c600000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120086,0x732a21e25540ca000733ba47d57364440073458e8e2dd2ecd006d8f0a013ba9e58006f090fe3325ec77006f2954727c1e93900613b1d585d0f67e006581567dbc60626006707c2355200c6a007dbb76a203ffbd10077d52aa1720af1e007bc6c9f164d7e300075c96920e79acf2007982dab2135e34500734c4ff1217cc090075f250938795434006f3db712256295200712e588fd89cb8e006731c9517e1281e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122203,0x6f01e5379f09e26006f1052a964cd4e300000000000000000006945e86060e1bd50069bf4dfab2bf01c00000000000000000005bdab724412c66b00618d592e0aa462600799142cd3e3f1d90073a54b70ca158cc0077939fd2bf1a781007191d6ff650594b00754efda669db48a006f19e031e8e83680071a91a41d2abcfd006b05074c3d763a2006d1ae0c05b9b68c00633b513ff70d26e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123808,0x69c2ab6dee1ab8c0000000000000000000000000000000000006539027924e525400000000000000000000000000000000000057e982fde5f8df700755d40e3737ca07006f6c97575f600be00735aa554653b1a6006d56cb5c709af2900711b780e33c30390069d74ed6afa86ff006d652ad7118b5500065a229ab8e86afe0067fa397f6f05b79005ddb0555d2fea6b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125030,0x7127e86673c0dc7006b339001f7d95a9006f2275a7889c54000691d8097fa944b7006bd3205ad268a0e00657e3bd2bd3880800691d71f04c044de006129a6cd2ffb60900638123d784e247c00552499990f0b8410000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 76296821133706155101126757032675682855386454338774547644034

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K1N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
