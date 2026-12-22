import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,34,30⟩
def factors := Factors.ofNum 5280 9807 5956

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53401118816ba600d53401118816ba60000000000000000000d73401118816ba600d73401118816ba60000000000000000000d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨523,65538,0xd5c1e78910d323d000000000000000000000000000000000000d72461bb8f28aee000000000000000000000000000000000000d7514e0b867a64100d905c541a0e149600d3fce44c365621300d95d64de728a77600d553bfb3981233700d9d1a8041fbb00900d5c2693eee0946f00db351ce65739c6e00d726049324c682f00db911be4c0619a800d75d6e0cb293f4300db9f1609ffefe0e00cfe57a01de12773000000000000000000000000000000000000d90b14b89baf307000000000000000000000000000000000000d95af7f7fc39fc2000000000000000000000000000000000000d98f9a475587acd00d755e51fded49ce00d72e45d4e4a85af00d7c84cd02edef0200d79381bbd2e1ed800d92feecdae44d0600d90b625cb38464100d992f406246e26b00d95ced62021ec5b00db03a177f2a90dc00d99e1e37bccae7200d9f4174a64acc6400d1e8e07513cb7ef⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨778,65538,0xd97158bb41f1e5800d93186072a1bc4600d990446d656ad5200d9483a1fc619f3000d99f7ade8ec8aac00d94a48c3cd13c5b00d98cbf3914ce12c00d923a61e52a2a5c00d92718afbb8d6ef00d71ca43cf01e7bf00d33a581e36221e900cdf42ad5fd0e960⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69717,0xd78e8b0e2d43ab300d794630cc5e004700d798399388a0e6200d5c1611e5996e5900d5ea9ece5bca4e000d7010f37592a68400cf407b4995d8fef00d1e4ee2ae19fdeb00d34a93f67bdc16f00dd4ad68394c4aa200d920a591b98f31b00dd2dc30104da7fe00d902ca888ccdce600dbfba6b763493b100d79ad6f707fde0e00db748f9ca88850800d70883ddd8378f600d98adb69a78fccd00d38080f5e6cf22c00d302800de04635b00c9264c4b0e2e2b900d78f6fdab49fdcf00d79547d94d3c36200d7991e600ffd17e00d5c2b196e93804500d5ebef46eb6b6cd00d701b773a0faf7a00cf460e4a2ff415300d1e7b7ab2ead69c00d34bf8b6a262dc900dbb9e406dd01ae900d9213686136117b00db9465ac6d5738700d90350beee6356500db5546aeccc057c00d79bbbc38f5a12900d9f75fa15b5a52600d7092c1a20081ee00d90bd87f45e427f00d381e5b60d55e8700d14717fbdfedd6200c92de313a28ca46⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨585,77514,0xd565ad3e1ef181a00d56b66477fb8e230000000000000000000d35b4a586c0e40e00d37b0f2e85556210000000000000000000cbc643b1a32299900cf22cf98ccb690300db90c51a90b000e00d750a4bf9a07e6d00db46c0dc1a39fb700d70c31758be772500d9e2e07e358ac1000d56f58ed0932a8400d932d7d4080f04b00d38ff9733d061c500d7117f03089025b00cfb3eef3f13676700cd953fff4ba8b1900c5487d19e70d9380000000000000000000d56761870728dee00d56d1d35a611bdf0000000000000000000d35d4e99c52b21e00d37d20ecac72f420000000000000000000cbcfe94043fa4d600cf25a6df144ddc100db0d98a61fea2b500d7520d6dcc6e8c600d9b97d822df83cb00d70d5c49c6fccb200d94752b35d5eb5100d57111a8962ddd100d7a2295ddb21ed200d39213c06aceda100d57684586b957f200cfb7097a65a3a4400cd165562e42fab100c534ca16021cae2⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨607,82982,0xd30f5a2a193471e000000000000000000000000000000000000cfe1dd9499b1802000000000000000000000000000000000000c96c4daaa4fd8bc00d97015886e32c5d00d52d5243d18a9c500d9173d0ae0bef4200d3bcc6dfab48cab00d77a655af810e5600d3134e738cb9d7600d5b0b2f491e19f200d1052bbfbee846b00d349b3d3963f84100cb938a866e3abfc00c9c7b868f33744b00c120c9e9d15eaaf000000000000000000000000000000000000d3115621fdc242d000000000000000000000000000000000000cfe5cc89a73156c000000000000000000000000000000000000c97096094cb584f00d7f1924366a7aa300d52f50323e59ab800d77b53d84acecc700d3bfd2460352cf100d701f943dd61fbc00d3154e61c77197500d528d4cd18fda9e00d10735337b93d0e00d1c7a79bca0d50200cb969f13099708d00c93cca8264f327d00c1185593dca495e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨680,87235,0xd580169df369fe900d1caad4c2337c1c00d5156156b35d64800d13ee427ce6a5b600d35f46bd371d89300cf696a6d5bdcb5e00d16e43190cdc2db00cd283262f19608e00cdd870d292fdb8900c71c3bd5a46439200c52ac1f091429d200bb94dab588b557f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨566,91170,0xcb8318a0865515300cb8fe2a18a30bff00cb9848e7367769200c7c1f90cbcd815600c90aded8dec9b7800c922bc47b476c6d42bf6bb492a2c495600c1ed4eff0fd3f6400c34ea40ef34cc8900d37ffee29c39fb700cf2ed253b2c24a700d3063f2429abe9e00cd8de8144dc21d200d13423a9b6f0b6400cb9e01de83a23ae00cf1fb07039f5bd300c931e11b6f9b1df00cb2df10ba57ed3d00c3847d46d773eba00c16746523b9fcb200b900a01ca74fc3100cb866895e3b5baa00cb933296e79165800cb9b98dc93d80e900c7c7d47dbeff07b00c90dcc915fdd30c00c925aa00358a40042bf88861fd35c43500c1f6d87ed7d9ffe00c35368ced74fcd600d372625dd42bbb400cf30ea4c020d29700d1fd3c3cf362def00cd90be9ab270bd400d12ce636f485fad00cba151d3e102e0600cf1c48e327bd48600c934ced3f0ae97400cb33ff20a9d7c9b00c3894206bb76f0700c168fc721d574eb00b9077899af968ce⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨613,94323,0xc7aaa14caa9514900c7b875e5c259ef40000000000000000000c3f87a8fdc0031a00c52a376ab00a4e20000000000000000000bd0ff4a6bd0952000bf365531ac8e03b00cfca417531e959c00cb645b6cde7d3b100cf2e49d3661f24600c9c35f2a5848ea300cd564304b02212f00c7c218ea05eb2fa00cb39a3532f9c6e700c548ed47de5ea1d00c768217babe423800bfc81a3ec57984b00bdb06c24d27d09900b52f4dd1496e5ce0000000000000000000c7b2398a44eb12a00c7c021bf429405c0000000000000000000c50285c52a5beda00c530bc02ec732500000000000000000000bd2a21a6f3479ac00bf42566f131b2b900cfbb142a730751c00cb699433045ac1500cf2644c06c0854000c9ca4dd78b6a60100cd4ee6a651fabf600c7c9d21f8c01b5400cb35d112fac9d0000c54f980424a761d00c76a4d7c2876d9e00bfd5019b770fbe400bdb200ba223cea200b53c4205c0c3f8c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨658,95900,0xc3dc575b9b950de000000000000000000000000000000000000c1338b7c36d7e3d000000000000000000000000000000000000b9b0cf16ea5f4d800cd00f8b6911435800c78ce50e05e766500cb4df19e7ed1c9600c5ef6ced4ee7eb500c97595d06f3cbd000c3e88e8a793ab4700c75633dd577422700c16162e48ab99e700c393b6d1c86e65600bbb6c215666871d00b9e3abdd1009a4400b124ecabc0b4174000000000000000000000000000000000000c3f356e74dbcc06000000000000000000000000000000000000c147732a79b0d94000000000000000000000000000000000000bb00f944093842000cfb41e1a178844400c79ce2ddc04c93100cf1b6013faa58cc00c70225f04ab8d3500cd3d038ccb248e500c3ffb481e35021500cb22622ac701f0500c175c78e24ed40800c7569496ac108dc00bbe09293cc8f5bc00bd9a6e0aaa67ee600b15f23cfec0cc55⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1544,96590,0xcbdcfdca740ea4100c3cf23b1f72db5a00cb33a748336524d00c320196bfac31a500c954c272aa82f5100c11b4ac0d37711b00c732094eabbcea400bd8e7b6384aef7600c3551383e50978500b7a8d8169a6dc7600b988f6e99d9d91b00ad57094727c4c3a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨905,116539,0xbf0b2203f35117600bf15de883feb84400bf1cebadefdf8e400b9f22bfc49fdc5a00bb27e6e973e8f6d00bb4293c15f68ecd42b1929ee247a647b00b3e18059597153100b54583e6d40a59d00c92a6566cd9ed0000c3668cfee067ce100c73ed79465f612100c16e487d607513c00c520ecc73708b0900bf21b9839f52f9000c1a5302adcff5f900bb53811833827b000bd70b80e84d90df00b5796450b724ceb00b3a0cccdf634ed600a9a054380ac1f30⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨301,113931,0xbb12d89eb59881d00bb1d1e91e3e47940000000000000000000b7136fed13d2ad100b746a2eb06ef7dc0000000000000000000af0a96b4f42fc2500b125db4e34edd8100c51f63ec97b44c400bf555a8c791373700c33a03c5c07520a00bd652eb33eb655000c12527040ecc74900bb244c5e18df42700bdc109522564e6500b768d7601e6e55700b9baea80820d03100b1b2e0d195ee0bf00afb659ca7fcd56b00a5c590a15cb23b1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,112304,0xb729d7dc25ee823000000000000000000000000000000000000b34b4810335fc06000000000000000000000000000000000000ab8f19c25311ae300c12052cff05a24f00bb56205d4c4eabd00bf40239aa19b89200b96c9e230699f5500bd31ae5bb28fe7d00b732411cc68eb1d00b9e17082dcb6d8800b37e0d621aefedc00b5eb9eab17392a500ad95d611465e9e500abdacb77bccd75800a1a516fdd70878e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨362,111536,0xbd2d3ef06cfa68e00b763b221dfab53300bb508ac9647dada00b57d5e4bf66a28600b94280aacddfe8300b34049856172c9f00b5f5c294e63fee700af7a9a0d92c624f00b1e20e07dce4d6700a929cd9b9f208a700a7c0ab88d9abe1a009d4152d1512bbc8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨330,112241,0xaf2c4397858c4df00af379904f501bd500af3f0a980cd71af00ab180c9a7677f8800ab4d95fbe67f2d100ab6c171f7525b1942a16ea72f216857300a3fa2ee986c4b1900a5594758f46cc6000b93fa43a46a080800b3752aa92ae209f00b7618689ec4293600b18adb9861778ba00b54bd1201e9025e00af441cd961a8e9c00b1ee897c2ca959e00ab7f7285bc14aba00ada86599e7d38c600a591b2ad6ae883a00a39032df8c6fe7400999d8011e1fa933⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨281,113162,0xab38f3552b0f23700ab4437c08d58c140000000000000000000a731e2cb5b24bae00a76c0cf18fefa0a00000000000000000009f0f595a5db7c9a00a13793233a874b800b54d42f3860e4f500af80aae6023aeee00b36e13a8717617600ad94a26c9ef890500b15715b7f530e6100ab4c157aa56f0f600af04e8b07d351a300a792ebfb2a2900700a9f345b4705199b00a1cf4c1d59c2488009fdaf3fb1fce79f0095de64775b1d575⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨305,113328,0xa752afb233a0ed4000000000000000000000000000000000000a36d9c7525365880000000000000000000000000000000000009ba277a6242f90800b15c0d2b44ca5ac00ab8ecc0883edac800af7e7fd57cb29e700a9a469c9c3077a400ad68a4fc65b507600a75c17b814f7f5e00ab167997731e18d00a3a6ee8b165aafd00a713e1cc3c42261009db1461056a2117009d07e32b10f753b0091c1742d00dc314⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨335,113427,0xad703c7f60e509d00a7a2b4679b7eb8100ab943109ddebd8500a5b8d002da42b6e00a97bd71da730fec00a36a88be9b7b73000a720b56dfb0d495009fa0eb1131b65a900a30df284c93621b00993c40d8ebf44470097f5757c1d0f456008d566ae4feceda1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,114479,0x9f524a623b19101009f5f1e84f25479c009f678b721685897009b33b79210f725b009b6eac01ba06136009b90437891bb0414291911222662b93e00950fa87cc6055500095718e7db16dd2d00a986d5e96abf02900a3b724533b67ace00a7a7a201415ab4e00a1c72e23d9ada7200a585298d9ec05c5009f6d48f1f37712900a31b4767dd85af7009ba59461f2c0e2b009dd99e8a9151abc0095ad78a5510c8890093c018e01631eff0089bf7da265e0755⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,115477,0x9b5f9923243148f009b6c50ac04953c60000000000000000000974ffc6335820eb00978ffba6e64f6d900000000000000000008f2b7a4b437d70000915127717e5428c00a595d78f45b6801009fc3146c727314b00a3b4c916e545307009dd0c2889b1779100a190c32caab5c1b009b7531a58316984009f2a26bc4226e770097bac1001becf6b009b16e409c0a98d90091f2d2139419f4300910b7afa48c947f008704da4e6acb993⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨275,115589,0x977c0a51653d8b6000000000000000000000000000000000000939250c29b55ff70000000000000000000000000000000000008bcf5cb05858d6700a1a5e8ae0a09926009bd1eef109c5141009fc695870de2d710099e17ec65c8135d009da413bbf39fefe009786a1a3ba47c47009b3ded8d491ada80093d15ad5ad9567a0097352194e35c8b1008dd75d474590573008d2aa8a0fc71abd0081eed4ffb09b45f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115583,0x9dbcb45dcbedc2c0097e7e5587626d11009bdf1288da31f840095f82037b90e26d0099b9ea2025476700093970647cd3a484009749fd6fc468766008fcc8f0cff5a87a009330405567dc23a00895ef163924814f0089126ecc3f599cc007d6d93a067bc669⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116251,0x8f819856837bdbc008f8f6249826f605008f9895ff6eacd11008b64003d9f00ff8008ba2d0d4deef568008bc65385963b17f0081f42a103a928550085473d82225fc460085ac8babd53c4e40099d2c012a5c8f990093fedb7d064a8d80097f25a8abf43ec7009304d0e096b756c0095c3f3d90e5c571008f9eae05ecfccf00093459d7a99d59a9008bdca49425151cd008f115ae06fdd9e70085eccc4b7a9c66d0083e5f389e60f3230079ffd8a430cd093⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116599,0x8b947625e3d3129008ba26c854d6687c0000000000000000000878b5ee14ba23220087d1532b87c169600000000000000000007f6cb67503b96b00081a06f23a2cdfc10095dd8e459685a3b00910501fe03c58250093fd6f41c68593a008f0ab354f6a90120091d0f4e7387d5f3008bac09bd119766e008f59604038be0b00087ff4c4cbe055bf008b46ebeb55a97f9008328b714e63eff000812f7aa6a853223007735e1c3f4f54a1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116012,0x87b0125d97df22900000000000000000000000000000000000083cdb83b498e9a70000000000000000000000000000000000007bd15ef86ba4f130091e49d5c187bc1d008d0905707ab837b009103f8efdbaef57008b10dfcea37ac9a008ddfec48a46ce570087bbacce3398f1e008b6bb62facf17d6008509d875ebdbeaf008763cb49e70e35b007f0cdffe9535e65007bb7bd8f1f17255006d2dfb8d5f7192e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115599,0x8de8f5504bb412200890b78c1ffeca33008d06e057c027040008713dea9353d5c90089e4599d612def30083bcee223b4bb480087683c05d3e8086007ff1411f201ed7f0083439099f3e92f90079174fbb6ec21560071f150f2040a2ed0065002862823b10e⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116538,0x7f78738c1eed26b007f8d05e02b3b066007f98abb015e4df3007b234cceb7778fc007b7802bd908c900007ba1b721c45142e006f5ddf1ae233bd00073a739f84d05f31007521796021bec530089e8cfa5f5750d600850a74e1764579400890344c6eba080200830dd7d6dc6377b0085ce85a0836d923007fa09b6f251063b008340cb5b9ae9752007bbc0ff62f649a7007dd5855d4dfe34300754f8146e8d0aa300690ceeb8ab87d4e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118183,0x7b5fbc606aeb46c007b715e9828adf3c0000000000000000000770e5a4ca9c703900775f991ae8b376e00000000000000000006b0789bda1d1fde006fb46afab5a674e0085d4bb9f0d2e8bd007ffbf1ed475455b0083e9c529177a2f7007df9dad9726c2060081ad48ae1024b12007b7d0ef446d618b007f289969686b8f2007791abcc1e4a3c60079dd4f2503a85e800715a0f4670b04f00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119228,0x774e1741f6e1573000000000000000000000000000000000000731bc2da44752b1000000000000000000000000000000000000670fc0906c6e5270081b4bd4b30e41c0007bd7784d195ddeb007fc4881ce2ae1040079d193da1441ff5007d89b8f394537ef00775b5a535ebe814007b103e84177e666007364e511e094f510075c8308feebd759006d04dd20e2b42960000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119967,0x7d901b409fa88b30077aec34167d7daa007b9b86f20ddb9450075a5afc59c2f8d0007961723e48fb897007333ecc5f6daf2f0075d9fbe802f301b006f1a97ed1f38f3c00716a54b7123914d006344df9f0f700c00000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2479062350935920077900994301833223628674825536704449463200697

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
