import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,70,30⟩
def factors := Factors.ofNum 4257 5089 4409

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33fa7f03529ad800d33fa7f03529ad80000000000000000000d53fa7f03529ad800d53fa7f03529ad80000000000000000000d73fa7f03529ad800d73fa7f03529ad800cf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨43,65538,0xd5d6aa19b6f5991000000000000000000000000000000000000d732de478395124000000000000000000000000000000000000d76751cb631a7ed00d911a643cbc69c800d509eb40561c5de00d96d4576b69fc8500d563192d05ca11500d9e71d53953cc7900d5d72bcf942bbc300db440ec93ff1e4a00d734811f1932e6500dba7b5b4eeed38600d77371cc8f340ef00dbc8382dafc858500d31b2396a832ce0000000000000000000000000000000000000d71f6811f0f2348000000000000000000000000000000000000d77686e260bc5cf000000000000000000000000000000000000d7b5510a1bfae1f00d572eea51261e6800d544f4112ad290d00d5ef14fcc1f64f700d5b1d490dadc20700d749f9017524f7300d71fb8a5f305be100d7b673f56a0376700d7788f445a0fc4500d91cc4da5b831e800d7c4618d90d564900d91f61623593ea800d32e78ca0c105f1⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨130,65538,0xd79ed467cab06db00d75626299f2b3c200d7c3ffd9ebb4f3900d771f47b83b37fa00d7da1cbeed9737300d7793afb4a73ca200d7cf0fb4878843a00d757cb652211ea800d770f961545c6d900d587c2e613eccf000d3ab6004a172e0d00cfdaa2a38026997⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨418,68774,0xd5fd42e3d866a7400d701f7c2f804a5800d70428da300a27e00d53c09c2aefdc7e00d5545870889cf5200d562320988b4bf100cfb2d4992eb909900d1b8db06179415000d31910640df6f7000db8c413ecf801f400d75b32e0b989b2400db6fec84b641fa200d73db1028589e6500db3e95fac46bd3e00d705a71ea01c19300d9ec6ba1d5c46ce00d56afbf245b83ed00d9254244b76c52c00d33e2c859dd7aa300d3c7ccdfa6f1d2b00c9e3ec9ea7b4c7c00d5f9909a9be1a3800d7001e9e59c223a00d7024fb591c7a6000d539343cfb1ae3000d55182ead4ba10500d55f5c83d4d1da400cfa544c534e34be00d1b2131c1aa936200d315ac6f0f8187900d912636db78a20c00d758e52694de9d300d7fefee0c3c735a00d73b8e1068a25ed00d7bb9f3f0441d9a00d703cdfa01d997500d7580cfa1af276f00d568266c91d55a000d599e8678d6192e00d33ac8909f623ac00d12660e8b1332cb00c9c4aa963e8d30c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨642,75783,0xd504c44ac5a504100d50858f3d5d40660000000000000000000d31a1f2ca598a1400d32ee5cc6b1c8f00000000000000000000cd4216388c3303c00cf2b84a87d79e0100db09cc6b307d12000d5c22094aba4ea500d9bda145be79e9800d571fa6ff2b6e0000d95708a84de000a00d50ad09ef011be700d7cfee3d243147500d33c86d5342527900d5cda246ec367fd00cf997c3aa73dca700cf43eb860693a6600c726b4e92329fc40000000000000000000d5006d2b7a7005800d503fc5c0ae5c420000000000000000000d313e1762ebd73300d3288b00c62d3620000000000000000000cd277a565c699fe00cf1d2b5ef23806c00d77289e78be205900d5bbce03d3bda5800d737c2a26aaf18000d56c87901be126600d5e14af32b41d5800d506704cfe9a08500d546cbd4a89dea800d33619951d7b41f00d345ee71d89187900cf8a7f52fbe21a800cbb91a5720e4ebb00c5d4161c9d4f731⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨497,80902,0xd1bf848363396c0000000000000000000000000000000000000cfb83418bf22abd000000000000000000000000000000000000cb12fdabe96c1ca00d91242d8e17bcd200d3c57605a528da400d7ad3c0c5ce2f0f00d35a6c3b6d4ebfd00d72fcac8430fc1c00d1c50c62f94c97500d571dbeb469398000cfd578d3a3dd2b600d33b4a90781159400cbcd963fb6aaeed00cb91d65c3746f0900c3324969f4ad40c000000000000000000000000000000000000d1b1bc5e7dee8a5000000000000000000000000000000000000cfa588ccbd4e194000000000000000000000000000000000000c9e11750c65bfb800d5800b3ea9cfb4b00d3ba937f4d7a2c100d52dd59f40b91e200d3515fc7e9a63c200d3aca3a25f9337400d1b730904ff4b7400d3064dd51ab8eb100cfc2675e750926e00cfc1527950c0a1000cba7748b7b9d2ac00c914665298169c000c1df2dfc2c1cb5a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨405,85098,0xd34d248a36c39ed00d171f4b7bd30e1e00d1f0b82f63d2a5100d1097a9d15f1e7400d14977f7e1b700f00cf3cbcd8cc1867000cf70a9dc4d8bcbb00cd1c5f786efcf1200cd1299cc09ac9f100c7848e7432ec0cb00c547698ce4a67c500bdad359eddd410f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨277,88847,0xcb81c1e7cd101d100cb8cf72db602ca100cb9453a292d888a00c904b87d375e61b00c92ceec9625116e00c943d856421fd0f8ac14dd5b908bd12900c378263be727a2f00c3f06e047208d3000d3553330d0ec15100cf0fd06f394906500d1e0917f97f1d4b00cd71ece2db21a3000d127d222dbf5b3000cb995780ad2464600cf2a046e6b060d200c9526267a3067e500cb76d7fa1c2b0b600c51d056c2ac006500c37604f9a47de3200bb468eedb4ca2f700cb82b625141da4700cb8deb6afd1051900cb9547dfd9e610100c905a10475d7a2b00c92dd750a0ca57e00c944c0dd809911f8ac153a3453b7c2ea00c37a1542072eeb000c3f25d0a92101b200d1b20968a38285800cf10635f72a85cd00d133791c2dc9b5200cd72b7460f7143100cf7c6adf7887edd00cb9a4bbdf431ebd00cd82f13fbd5c7fd00c9534aeee17fbf600c9f0cab53b561c200c51dfcef3ac3aa600c1eb5d6a02fe56000bb49b0406d2e243⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨384,91543,0xc7e6bcb5e37d12d00c7f3eefb999ca370000000000000000000c556271c659058400c585e11e63adfb60000000000000000000bf258f51b9a8a5a00c10c73a940baa8f00cfc83ddad96d05400cb6718a9f3db2f300cf3808bcefdfe6400c9da38219316dae00cd757a3fc0118af00c7fd1ca13f7a17d00cb752ed7893b32c00c5a5a37fed5c98b00c7f945f8240aee500c173c2a64f2fe7800c1104c93e5089f100b7c8c0258c958c80000000000000000000c7e8b99bda00f4b00c7f5f18774963800000000000000000000c5576d2bbe913bd00c58739d210929b30000000000000000000bf21491cc40de3100c10ca803f59bfd200cf22cd7801620fd00cb689a392b0ff4f00cd90272a8ccb41600c9dc2b71e168abb00cbe0facfc7a0fa100c7ff23062e1e51400c9e426b8803b0f600c5a70807f3597b100c74b77716485b0a00c17425a9856feb000bf68851abb0ccd800b79f6b61a457010⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨473,92637,0xc537b254cf73f68000000000000000000000000000000000000c1d8f9f1a273ce5000000000000000000000000000000000000bd014188309d5d500cd2250796a82aa700c7c6ca846e3c0b300cb892f69e29e22200c7299fbc69cdd4400c9d3c39576344f400c53e26e5065b6e100c7d4a6a8636e31500c30652f263bedc900c541ab9ba1d8c1000bda63471a5d221000bd5eb1b99f71a9900b509b519b3241fa000000000000000000000000000000000000c53ffd4d5e68dc0000000000000000000000000000000000000c1e75529e7468b0000000000000000000000000000000000000bd0c3f95f9397c000cf45814aa233d1400c7d2440bf72a78f00cdb8d871305e5d400c731132da13ee4300cd063b7156182b400c54676ff063fa3400cb06babdfe5dd2600c30d8f8ae60e22a00c768a970d74f0f200bdb36fb7d3d7eef00bf893434a78d68900b50147d3be38d7a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨946,93016,0xcb97d94a4fae6d600c52a038f921a78700cb12f332256e3b800c384be0f7ec067800c944e2eabd1eea200c19d8460ed38b0600c74075b47cf5bd700bf4c003c5418c3a00c3a4bb47d3365d300b9e16fac6d8b09300bbc5843c6c1706200b14a63b32d03fb3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨600,98372,0xbf0f1ab0136caa200bf1751562a8d12900bf1cb64bd1e5cf900bb5c8b9f7cf44aa00bb8f416e1f3d95f00bbac26496a4d47400b502cfdd7cbfb8600b704298b235711c00b7519b74acb2a4f00c753a3b720b0c1000c1d4e7b45c7328900c5b096773808ec600c1203bfab6cda6000c3e1b3abc0642b900bf2063227ae4c7b00c1bde72b74629b300bbbe7c1116475a200bf115dc18841a5600b78101143d61d2e00b73b23a8f7e580800adf7b7ff75e87a1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨333,99471,0xbb5dc45922437a400bb672b6acb822410000000000000000000b7dda3fa9910b8c00b90db49edfaeb4c0000000000000000000b1a7e7a24052b2500b376b133937962400c3b98c7eef7c50d00bf2b07d2235423f00c316a178ccb410000bd6ceb97f7a352300c135ac4f2b5712c00bb6db68d0cb04e500bf23e9e5837282500b9223bc482050da00bb8186a18a4169a00b3ff1d4dbb5a21300b3b1c9c4e497f9f00ab3b32f5c3921f2⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨388,99638,0xb7d09211190ef2e000000000000000000000000000000000000b55467685f83a61000000000000000000000000000000000000af704d439d2d20000c11e3db07f7c21000bb805303cfa511000bf6949ecb0c33ee00b9d5c1e195a1ecd00bd9347528153faa00b7d9d0f4803833800bb7f14e1c8f403700b576ba40dd23cc700b7fb55e768700d100b127efa5a2d534100b113bf40d57e64300a76e31d931d8011⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨462,99928,0xbd78729ce84cddf00b7f42248b5e897c00bbd953f8dde58a100b7304c88295e82700bb063bd10f3ff1900b52f9647017cfc900b7e86a8138c31e400b1cb9c3872f7e1d00b53238270bb498200ad3591a77052d1c00ad450202a6f265a00a37fe5485b6a9d1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨333,101093,0xb163a94667831c200b16e676b2179f3100b17575a250c815200adba7a9cf8ac69000adfb787fe21b1f000af10404525b3e3b8aa732aca2a9484f400a93945746ae3c6f00a99919bf109a91800b9f02d7d37fab2c00b54468ab0135b4f00b9337ec3271474200b3843dd9f0ba75200b74d5484fe20ba200b17a4432553907200b52bf642cda829a00af1c001df66c90800b162aed3dbe539300a9d3bfb6856b0cb00a9834116176fb8b00a11f6a3c0d617d4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,102038,0xadc82da854a63a500add48050710f9450000000000000000000ab2d527bcd6fcf200ab54bc7be2106c00000000000000000000a50338b66d6dfc400a5c7665b718c15c00b73e8505b8eda3800b19b97bcb46bc6800b587ce9ecd3fc9000afe96ad9de0ac6200b3a7f77a69a6c5d00addd139e4c4474300b1843b13161673a00ab6ef01d1f6fb3e00adef7ac20abadc500a73749c116d89de00a70f52ca83b6904009d7d1c9647d4320⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,102182,0xab2d66852e659e6000000000000000000000000000000000000a7accdb0f579a41000000000000000000000000000000000000a1c7f2e7d8f03b200b39a43a5e49890500af06fbb40dade8c00b1f8cee0aa2746500ad3940583d44e3000b1125fc25c0ca9400ab33710b0801d6e00adfb023ee409fa600a7d86e14e1dc88f00ab461cd1d295e2c00a36b1433c713d1600a3602f5dfd414140099c22c0ce111d6a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨435,102415,0xb10c2143265fbd400ab54716bf05751900af48ee1f11a0cd200a9941d668f6dfbd00ad6371b52f3928100a7890cd1efb98d200ab42cd98eab3b1f00a5222ae6da86e8300a78b725da8f879a009f82421a00b363a009fa49ce147a63eb0095e235a9e71a376⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨308,103480,0xa3cd8d7364b8b6b00a3db7606612a66900a3e4988218c51cc00a11a2546bcdf31000a1432d571b2bf8700a15a8e699f3fbb18a9989676519264c7009b8bd1bc5abc3d3009d01b1b1fbdf86200ad601b22fe08cad00a7b88b009f964fd00abaa7208ccaab9500a701982b2f3351600a9c3dc99caf363800a3ead1b3809306400a78e07a534a079400a16964532ab43fb00a3cf26716a0f5df009d264860817c283009d0019c21db375200936e54d54ef24ac⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨283,104280,0xa129bb2da48c7e800a131b8876ea138900000000000000000009d83af37595d60c009db5acdf395a1c10000000000000000000975006efa49c632009922ed11c82c0ed00a9c3ef05f6e9d6800a517bcb1a2ff63200a910174cc9a5d6000a345ad981e901f100a720758af0fd50400a13747d3f1de20200a5033e5969b75af009dd6e6c3b23c85200a14613a10f9c18900998bafee4b2aea1009969d01ca974cab008feae24e4b2b6ba⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨340,104285,0x9d8c4b20b02805d0000000000000000000000000000000000009b162233dfcd8bd0000000000000000000000000000000000009529730e9bca5c300a723f2707e9dcc600a166f0d88a8c27600a56023b8b87d6a7009fa33ddc60062fb00a377a2c1487f67c009d942873dbaa75d00a15528f22c64b5f009b31f0bfa1007c3009db11e4de094b8f0095d3cd021758e590095da15ee48aded1008d25b4ff04612d2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104416,0xa37f86a220a6049009dd37041fc391b900a1cdb0293d594bd009d1054fb21898be009fea2618dd8c270009b04832cf3a6681009db62dc73e2daf100977bc6a9e660eff009b0980ad06a08180091fab924f8ef60c00931e157cb5add560089277be53edc23c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105085,0x9737a72c3da9d600097407a7c33f37330097465e3c94fd0e9009380f63f34404570093b4c246a10aaa10093d20a71be50b11008d09239981da24d008f168bd9e1a45bc008f5faee63061a17009ff33aadf38c819009b2f741f94f2fae009f29de209f7951a00995dc317e1738ed009d37c526eef92a900974a44b786e761e009b1008247b7ba760093e4716bf483ec200973cca0a89e79ee008f8e11e807b2b65008f4b151f5ded0620085c1e5bccd59c5d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105317,0x9396754a199e8430093a0d850ce80c840000000000000000000910c4e49f42ab1f00912ca221e260032000000000000000000089d2c4e3f2d8edd008b9e73e3a2a6a05009d3cf3c3e4e7fbb009780f5d9d329d39009b7a3619c0aa9aa0095bc680ecd1aabd00998ea2395447d280093a7f5784f9f5470097653d1f0a54041009141c748893d51a0093c3baefdccd6a1008d12f26b941d986008bda719ab3da440008334b548c425209⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104743,0x910593b496b9a930000000000000000000000000000000000008d6d39368b084e90000000000000000000000000000000000008751c6e12a99d7f009989266a2b0d59a0093ddcde5d5bba620097d781faaaa2e98009315882a286535e0095f4c7f598ad2be00910aacb2ed4deb20093c4d3d8635eefc008d91a951d00c11900911cc0c4fce3e670089273cd83ed48990087ae0b87e001b2c007b64fba74aa9654⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104696,0x95d8646e273b79e00911ec5d2168ef0000951aaf89a6b09d4008f4bf73fb883ffa0093294d813b120a5008d39238cf3e2891009104d1f2bf0cb970089b708854f6aeac008d28601a6a2b8330083aa933319b8add0081063083d5a8c08007509766a244dcbe⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106076,0x8935f6e58bbb3aa008944714d895923300894ca3e1d136de1008531e6fb20e75a200857cb1d044aec4c0085a1842880fbb1c007b1a71bba0697b3007f4700ada257053007fbdea2d7f3bcb00093150e494450a09008d4e88232f1d5d70091452b1196e43c8008b79d81d2ebe4d0008f48dec0f89220900895239cfb865eef008d0be8dd87a85f50085b8c744c737e0a00890191ee3b74ae80081021b7f9d8ae29007901827b54552b500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108140,0x854876d7678df3c0085560cbb34e7c82000000000000000000081466604d90f1de0081923448bc76d74000000000000000000075a97f7ca960ed4007b5131e606b27c5008f324064b5ce17800896ed09f84806aa008d5ffe2098c8514008794e3251394453008b5b52c8a95000c00855f13b3d0d7773008917070e14d0ec10081c0fcd1d602c8b00851c52a1e0b35fd007d0a8a59718bed40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109503,0x815c176abdbce030000000000000000000000000000000000007d7287b3b90919f00000000000000000000000000000000000071b6c29f1cc45f8008b44912df8bc6e3008582b3ac69c58ca00897067ca12df3ad0083a550cb46d4388008766b1a179f123500816754c1c4d794700851ce8860c105fe007dbaaf23f4f410700811f94e7708e30a0077931bd914becb00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110645,0x874e51bde033cc600818c9141b7cf87f008576af11e309c34007fa99c87d6aaad2008364daa2c7745d8007d5f30ee6f147f200810e3dd2c34afa800797ed78b265ee47007bd8fcf5f9a3129006f06438ec570e6f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 456000989481222625812612577075373295980074277009619107979429279

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
